"""ElGamal Encryption - antarmuka PySide6. Jalankan: python app_pyside.py"""
from __future__ import annotations

import base64
import binascii
import re
import secrets
import sys
from dataclasses import dataclass

from PySide6.QtCore import Qt, QThread, Signal
from PySide6.QtGui import QFont, QFontDatabase, QTextOption
from PySide6.QtWidgets import (
    QApplication, QComboBox, QFrame, QGridLayout, QHBoxLayout,
    QLabel, QLineEdit, QMainWindow, QMessageBox, QPlainTextEdit, QPushButton,
    QScrollArea, QTreeWidget, QTreeWidgetItem, QVBoxLayout, QWidget,
)


FORMATS = ("UTF-8", "Hex", "Base64")


def text_to_bytes(text: str, fmt: str) -> bytes:
    if fmt == "UTF-8":
        return text.encode("utf-8")
    if fmt == "Hex":
        clean = "".join(text.split())
        if clean[:2].lower() == "0x":
            clean = clean[2:]
        try:
            return bytes.fromhex(clean)
        except ValueError:
            raise ValueError("Input Hex tidak valid.") from None
    if fmt == "Base64":
        try:
            return base64.b64decode("".join(text.split()), validate=True)
        except (binascii.Error, ValueError):
            raise ValueError("Input Base64 tidak valid.") from None
    raise ValueError(f"Format tidak dikenal: {fmt}")


def bytes_to_text(data: bytes, fmt: str) -> str:
    if fmt == "UTF-8":
        try:
            return data.decode("utf-8")
        except UnicodeDecodeError:
            raise ValueError(
                "Hasil dekripsi bukan UTF-8 yang valid. "
                "Coba format Hex atau Base64, atau periksa kunci."
            ) from None
    if fmt == "Hex":
        return data.hex()
    if fmt == "Base64":
        return base64.b64encode(data).decode("ascii")
    raise ValueError(f"Format tidak dikenal: {fmt}")


# Kunci   : p prima, g generator, x privat, y = g^x mod p
# Enkripsi: c1 = g^k mod p; c2 = m * y^k mod p
# Dekripsi: s = c1^x mod p; m = c2 * s^-1 mod p
# Mode teks: byte dipecah jadi blok, tiap blok diberi penanda 0x01 di depan.


Step = tuple  # (judul: str, baris: list[str])

MODE_TEXT = "Teks / Byte (per blok)"
MODE_INT = "Integer (test vector)"
MODES = (MODE_TEXT, MODE_INT)

# Contoh Stinson
EXAMPLE = {
    "p": "2579", "g": "2", "x": "765", "y": "949",
    "k": "853", "m": "1299", "cipher": "435,2396",
}


def mod_exp(base: int, exp: int, mod: int, rows: list | None = None) -> int:
    """Square-and-multiply (bit tertinggi dulu). `rows` diisi bila ingin trace."""
    if exp < 0:
        raise ValueError("Eksponen negatif tidak didukung.")
    if mod == 1:
        return 0
    base %= mod
    result = 1
    for i, bit in enumerate(bin(exp)[2:] if exp else "", 1):
        result = result * result % mod
        note = f"kuadrat -> {result}"
        if bit == "1":
            result = result * base % mod
            note += f"; kali {base} -> {result}"
        if rows is not None:
            rows.append(f"bit {i} = {bit}: {note}")
    return result


def mod_inverse_steps(a: int, m: int) -> tuple[int, list[str]]:
    """Invers modular lewat algoritma Euclid diperluas, beserta tabel langkahnya."""
    r0, r1 = m, a % m
    t0, t1 = 0, 1
    rows: list[str] = []
    while r1 != 0:
        q = r0 // r1
        rem = r0 - q * r1
        new_t = t0 - q * t1
        rows.append(f"{r0} = {q}*{r1} + {rem}   | t = {new_t}")
        r0, r1 = r1, rem
        t0, t1 = t1, new_t
    if r0 != 1:
        raise ValueError("Invers modular tidak ada (gcd(a, m) != 1).")
    return t0 % m, rows


def mod_inverse(a: int, m: int) -> int:
    return mod_inverse_steps(a, m)[0]


def _clip(rows: list[str], head: int = 12, tail: int = 4) -> list[str]:
    if len(rows) <= head + tail + 1:
        return rows
    return rows[:head] + [f"... ({len(rows) - head - tail} langkah dilewati) ..."] + rows[-tail:]


def _sieve(limit: int) -> list[int]:
    flags = [True] * (limit + 1)
    flags[0] = flags[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if flags[i]:
            for j in range(i * i, limit + 1, i):
                flags[j] = False
    return [i for i, f in enumerate(flags) if f]


SMALL_PRIMES = _sieve(1000)


def is_probable_prime(n: int, rounds: int = 40) -> bool:
    """Uji Miller-Rabin."""
    if n < 2:
        return False
    for sp in SMALL_PRIMES:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for _ in range(rounds):
        a = secrets.randbelow(n - 3) + 2
        x = mod_exp(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


@dataclass
class KeyPair:
    p: int
    g: int
    x: int  # privat
    y: int  # publik


def generate_safe_prime(bits: int) -> int:
    """p = 2q+1 dengan p dan q prima, panjang p tepat `bits` bit."""
    if bits < 16:
        raise ValueError("Ukuran p minimal 16 bit.")
    while True:
        q = secrets.randbits(bits - 1) | (1 << (bits - 2)) | 1
        p = 2 * q + 1
        if any(q % sp == 0 or p % sp == 0 for sp in SMALL_PRIMES):
            continue
        if is_probable_prime(q, 1) and is_probable_prime(p, 1) \
                and is_probable_prime(q) and is_probable_prime(p):
            return p


def find_generator(p: int) -> int:
    """Akar primitif untuk safe prime p: g^2 != 1 dan g^q != 1 (q = (p-1)/2)."""
    q = (p - 1) // 2
    while True:
        g = secrets.randbelow(p - 3) + 2
        if mod_exp(g, 2, p) != 1 and mod_exp(g, q, p) != 1:
            return g


def generate_keys(bits: int = 128) -> KeyPair:
    p = generate_safe_prime(bits)
    g = find_generator(p)
    x = secrets.randbelow(p - 3) + 2  # 2 .. p-2
    return KeyPair(p, g, x, mod_exp(g, x, p))


def random_k(p: int) -> int:
    return secrets.randbelow(p - 2) + 1  # 1 .. p-2


def _exp_block(label: str, base: int, exp: int, mod: int, trace: bool):
    rows = [] if (trace and exp.bit_length() <= 48) else None
    res = mod_exp(base, exp, mod, rows)
    if not trace:
        return res, None
    lines = [f"{label} = {base}^{exp} mod {mod}"]
    if rows is not None:
        lines.append(f"Eksponen biner = {bin(exp)[2:]}")
        lines += rows
    else:
        lines.append(f"(eksponen {exp.bit_length()} bit, tabel square-and-multiply tidak ditampilkan)")
    lines.append(f"{label} = {res}")
    return res, lines


def encrypt_block(m: int, p: int, g: int, y: int, k: int, trace: bool = False):
    c1, l1 = _exp_block("c1", g, k, p, trace)
    s, l2 = _exp_block("s", y, k, p, trace)
    c2 = m * s % p
    if not trace:
        return c1, c2, None
    steps: list[Step] = [
        ("1. Parameter", [
            f"p = {p}", f"g = {g}", f"y = {y}  (kunci publik)",
            f"m = {m}  (blok plainteks, 1 <= m <= p-1)"]),
        ("2. Nilai k", [f"k = {k}  (1 <= k <= p-2)"]),
        ("3. c1 = g^k mod p", l1),
        ("4. s = y^k mod p  (rahasia bersama)", l2),
        ("5. c2 = m * s mod p", [
            f"m * s = {m} * {s} = {m * s}",
            f"c2 = {m * s} mod {p} = {c2}"]),
        ("6. Hasil", [f"Cipherteks (c1, c2) = ({c1}, {c2})"]),
    ]
    return c1, c2, steps


def decrypt_block(c1: int, c2: int, p: int, x: int, trace: bool = False):
    s, l1 = _exp_block("s", c1, x, p, trace)
    inv, rows = mod_inverse_steps(s, p)
    m = c2 * inv % p
    if not trace:
        return m, None
    steps: list[Step] = [
        ("1. Parameter", [
            f"p = {p}", f"x = {x}  (kunci privat)", f"c1 = {c1}", f"c2 = {c2}"]),
        ("2. s = c1^x mod p", l1),
        ("3. s^-1 mod p  (Euclid diperluas)", [
            f"Cari invers dari {s} modulo {p}"] + _clip(rows) + [
            f"s^-1 = {inv}",
            f"Cek: s * s^-1 mod p = {s * inv % p}  (harus 1)"]),
        ("4. m = c2 * s^-1 mod p", [
            f"c2 * s^-1 = {c2} * {inv} = {c2 * inv}",
            f"m = {c2 * inv} mod {p} = {m}"]),
        ("5. Hasil", [f"Plainteks (integer) m = {m}"]),
    ]
    return m, steps


def block_size(p: int) -> int:
    n = (p.bit_length() - 1) // 8 - 1
    if n < 1:
        raise ValueError("p terlalu kecil untuk mode teks (minimal 17 bit). Gunakan mode Integer.")
    return n


def encrypt_bytes(data: bytes, p: int, g: int, y: int, first_k: int | None = None):
    size = block_size(p)
    chunks = [data[i:i + size] for i in range(0, len(data), size)]
    blocks: list[tuple[int, int]] = []
    steps: list[Step] = []
    for i, chunk in enumerate(chunks):
        m = int.from_bytes(b"\x01" + chunk, "big")
        k = first_k if (i == 0 and first_k is not None) else random_k(p)
        c1, c2, st = encrypt_block(m, p, g, y, k, trace=(i == 0))
        blocks.append((c1, c2))
        if i == 0:
            steps = [
                ("0. Pemecahan blok", [
                    f"Total {len(data)} byte -> {len(chunks)} blok (maks {size} byte/blok)",
                    f"Blok #1 (hex)  = {chunk.hex()}",
                    f"Dengan penanda = 01{chunk.hex()}",
                    f"m = {m}"]),
            ] + st
    return blocks, steps


def decrypt_bytes(blocks: list[tuple[int, int]], p: int, x: int):
    out = bytearray()
    steps: list[Step] = []
    for i, (c1, c2) in enumerate(blocks):
        m, st = decrypt_block(c1, c2, p, x, trace=(i == 0))
        raw = m.to_bytes((m.bit_length() + 7) // 8, "big")
        if not raw or raw[0] != 1:
            raise ValueError(f"Blok #{i + 1} tidak valid: kunci atau cipherteks salah.")
        out += raw[1:]
        if i == 0:
            steps = st + [("6. Integer -> byte", [
                f"m (hex) = {raw.hex()}",
                f"Buang penanda 01 -> {raw[1:].hex()}",
                f"Total {len(blocks)} blok dipulihkan."])]
    return bytes(out), steps


def format_cipher(blocks: list[tuple[int, int]]) -> str:
    return "\n".join(f"{a},{b}" for a, b in blocks)


def parse_cipher(text: str) -> list[tuple[int, int]]:
    nums = [int(n) for n in re.findall(r"\d+", text)]
    if len(nums) % 2:
        raise ValueError("Cipherteks harus berisi pasangan (c1, c2); jumlah angka ganjil.")
    return [(nums[i], nums[i + 1]) for i in range(0, len(nums), 2)]


def parse_int(value: str, name: str) -> int:
    s = (value or "").strip().replace("_", "").replace(" ", "")
    if not s:
        raise ValueError(f"{name} belum diisi.")
    try:
        return int(s, 16) if s.lower().startswith("0x") else int(s)
    except ValueError:
        raise ValueError(f"{name} harus berupa bilangan bulat.") from None


_KNOWN_PRIMES: set[int] = set()  # p yang sudah lolos uji (agar tidak diuji ulang)


def _check_p(p: int) -> None:
    if p in _KNOWN_PRIMES:
        return
    rounds = 40 if p.bit_length() <= 512 else 6
    if p < 5 or not is_probable_prime(p, rounds):
        raise ValueError("p harus bilangan prima (minimal 5).")
    _KNOWN_PRIMES.add(p)


def _params(p_s: str, g_s: str) -> tuple[int, int]:
    p = parse_int(p_s, "p")
    _check_p(p)
    g = parse_int(g_s, "g")
    if not 1 < g < p:
        raise ValueError("g harus lebih besar dari 1 dan lebih kecil dari p.")
    return p, g


def _check_x(x: int, p: int) -> None:
    if not 1 <= x <= p - 1:
        raise ValueError("x harus berada di antara 1 dan p-1.")


def compute_public(p_s: str, g_s: str, x_s: str) -> str:
    p, g = _params(p_s, g_s)
    x = parse_int(x_s, "x")
    _check_x(x, p)
    return str(mod_exp(g, x, p))


def encrypt_request(mode, fmt, plain, p_s, g_s, x_s, y_s, k_s):
    p, g = _params(p_s, g_s)
    if (y_s or "").strip():
        y = parse_int(y_s, "y")
    elif (x_s or "").strip():
        x = parse_int(x_s, "x")
        _check_x(x, p)
        y = mod_exp(g, x, p)
    else:
        raise ValueError("Isi y (kunci publik), atau isi x agar y dihitung otomatis.")
    if not 1 <= y <= p - 1:
        raise ValueError("y harus berada di antara 1 dan p-1.")
    k = None
    if (k_s or "").strip():
        k = parse_int(k_s, "k")
        if not 1 <= k <= p - 2:
            raise ValueError("k harus memenuhi 1 <= k <= p-2.")

    if mode == MODE_INT:
        m = parse_int(plain, "Plainteks (integer)")
        if not 1 <= m <= p - 1:
            raise ValueError("Plainteks integer harus memenuhi 1 <= m <= p-1.")
        c1, c2, steps = encrypt_block(m, p, g, y, k if k is not None else random_k(p), trace=True)
        return f"{c1},{c2}", steps

    data = text_to_bytes(plain, fmt)
    if not data:
        raise ValueError("Plainteks kosong.")
    blocks, steps = encrypt_bytes(data, p, g, y, k)
    return format_cipher(blocks), steps


def decrypt_request(mode, fmt, cipher, p_s, x_s):
    p = parse_int(p_s, "p")
    _check_p(p)
    x = parse_int(x_s, "x")
    _check_x(x, p)
    blocks = parse_cipher(cipher)
    if not blocks:
        raise ValueError("Cipherteks kosong.")
    for c1, c2 in blocks:
        if not (1 <= c1 <= p - 1 and 1 <= c2 <= p - 1):
            raise ValueError("Nilai c1 dan c2 harus berada di antara 1 dan p-1.")
    if mode == MODE_INT:
        if len(blocks) != 1:
            raise ValueError("Mode integer hanya untuk satu pasang (c1, c2).")
        m, steps = decrypt_block(blocks[0][0], blocks[0][1], p, x, trace=True)
        return str(m), steps
    data, steps = decrypt_bytes(blocks, p, x)
    return bytes_to_text(data, fmt), steps


# 2048/3072/4096 bit memakai safe prime standar RFC 3526 (g = 2)
KEY_SIZES = (
    (512, "512 bit - demo (prima dibangkitkan sendiri)"),
    (1024, "1024 bit - keamanan 80-bit (prima dibangkitkan sendiri)"),
    (2048, "2048 bit - keamanan 112-bit ★ Disarankan"),
    (3072, "3072 bit - keamanan 128-bit"),
    (4096, "4096 bit - keamanan 152-bit"),
)
STD_GROUPS = {2048: 124476, 3072: 1690314, 4096: 240904}  # konstanta c RFC 3526
_STD_CACHE: dict[int, int] = {}


def _pi_scaled(bits: int) -> int:
    """floor(pi * 2^bits) lewat rumus Machin."""
    guard = 64
    one = 1 << (bits + guard)

    def arctan_inv(x: int) -> int:
        x2 = x * x
        term = one // x
        total = term
        n, sign = 1, -1
        while term:
            term //= x2
            n += 2
            total += sign * (term // n)
            sign = -sign
        return total

    return (4 * (4 * arctan_inv(5) - arctan_inv(239))) >> guard


def standard_prime(bits: int) -> int:
    if bits not in STD_GROUPS:
        raise ValueError(f"Tidak ada grup standar {bits} bit.")
    if bits not in _STD_CACHE:
        p = (1 << bits) - (1 << (bits - 64)) - 1 + (1 << 64) * (_pi_scaled(bits - 130) + STD_GROUPS[bits])
        _STD_CACHE[bits] = p
        _KNOWN_PRIMES.add(p)
    return _STD_CACHE[bits]


def generate_keys_for(bits: int) -> KeyPair:
    if bits in STD_GROUPS:
        p = standard_prime(bits)
        x = secrets.randbelow(p - 3) + 2
        return KeyPair(p, 2, x, mod_exp(2, x, p))
    return generate_keys(bits)


def manual_keys(p_s: str, g_s: str, x_s: str) -> KeyPair:
    p = parse_int(p_s, "p")
    _check_p(p)
    g = parse_int(g_s, "g")
    if not 1 < g < p:
        raise ValueError("g harus lebih besar dari 1 dan lebih kecil dari p.")
    x = parse_int(x_s, "x")
    _check_x(x, p)
    return KeyPair(p, g, x, mod_exp(g, x, p))


# Format kunci: Base64(magic | len|p | len|g | len|y atau x), len = 4 byte
_MAGIC_PUB, _MAGIC_PRIV = b"EGPU1", b"EGPR1"


def _b64_clean(text: str, label: str) -> bytes:
    try:
        return base64.b64decode("".join((text or "").split()), validate=True)
    except ValueError:
        raise ValueError(f"{label} bukan Base64 yang valid.") from None


def _pack(magic: bytes, vals) -> str:
    out = bytearray(magic)
    for v in vals:
        b = v.to_bytes(max(1, (v.bit_length() + 7) // 8), "big")
        out += len(b).to_bytes(4, "big") + b
    return base64.b64encode(bytes(out)).decode("ascii")


def _unpack(text: str, magic: bytes, other: bytes, label: str) -> list[int]:
    if not (text or "").strip():
        raise ValueError(f"{label} masih kosong.")
    raw = _b64_clean(text, label)
    if raw.startswith(other):
        raise ValueError(f"Ini {'kunci publik' if other == _MAGIC_PUB else 'kunci privat'}, "
                         f"bukan {label.lower()}.")
    if not raw.startswith(magic):
        raise ValueError(f"{label} tidak dikenali (bukan kunci ElGamal aplikasi ini).")
    pos, vals = len(magic), []
    for _ in range(3):
        if pos + 4 > len(raw):
            raise ValueError(f"{label} rusak (terpotong).")
        n = int.from_bytes(raw[pos:pos + 4], "big")
        pos += 4
        if n == 0 or pos + n > len(raw):
            raise ValueError(f"{label} rusak (panjang tidak cocok).")
        vals.append(int.from_bytes(raw[pos:pos + n], "big"))
        pos += n
    if pos != len(raw):
        raise ValueError(f"{label} rusak (data berlebih).")
    return vals


def export_public(kp: KeyPair) -> str:
    return _pack(_MAGIC_PUB, (kp.p, kp.g, kp.y))


def export_private(kp: KeyPair) -> str:
    return _pack(_MAGIC_PRIV, (kp.p, kp.g, kp.x))


def import_public(text: str) -> tuple[int, int, int]:
    p, g, y = _unpack(text, _MAGIC_PUB, _MAGIC_PRIV, "Kunci publik")
    _check_p(p)
    if not (1 < g < p and 1 <= y <= p - 1):
        raise ValueError("Kunci publik tidak valid (g atau y di luar rentang).")
    return p, g, y


def import_private(text: str) -> tuple[int, int, int]:
    p, g, x = _unpack(text, _MAGIC_PRIV, _MAGIC_PUB, "Kunci privat")
    _check_p(p)
    if not 1 < g < p:
        raise ValueError("Kunci privat tidak valid (g di luar rentang).")
    _check_x(x, p)
    return p, g, x


def encrypt_message(text: str, public_key: str):
    p, g, y = import_public(public_key)
    data = (text or "").encode("utf-8")
    if not data:
        raise ValueError("Plainteks masih kosong.")
    blocks, steps = encrypt_bytes(data, p, g, y)
    w = (p.bit_length() + 7) // 8
    raw = b"".join(a.to_bytes(w, "big") + b.to_bytes(w, "big") for a, b in blocks)
    return base64.b64encode(raw).decode("ascii"), steps


def decrypt_message(cipher_b64: str, private_key: str):
    p, g, x = import_private(private_key)
    if not (cipher_b64 or "").strip():
        raise ValueError("Cipherteks masih kosong.")
    raw = _b64_clean(cipher_b64, "Cipherteks")
    w = (p.bit_length() + 7) // 8
    if not raw or len(raw) % (2 * w):
        raise ValueError("Panjang cipherteks tidak cocok dengan ukuran kunci privat.")
    blocks = [(int.from_bytes(raw[i:i + w], "big"), int.from_bytes(raw[i + w:i + 2 * w], "big"))
              for i in range(0, len(raw), 2 * w)]
    for c1, c2 in blocks:
        if not (1 <= c1 <= p - 1 and 1 <= c2 <= p - 1):
            raise ValueError("Cipherteks tidak cocok dengan kunci privat ini.")
    data, steps = decrypt_bytes(blocks, p, x)
    return bytes_to_text(data, "UTF-8"), steps


def self_test() -> list[tuple[str, bool, str]]:
    results: list[tuple[str, bool, str]] = []

    p, g, x, y = (int(EXAMPLE[k]) for k in ("p", "g", "x", "y"))
    m, k = int(EXAMPLE["m"]), int(EXAMPLE["k"])
    c1, c2, _ = encrypt_block(m, p, g, y, k)
    results.append(("Enkripsi contoh Stinson -> (435, 2396)", (c1, c2) == (435, 2396), f"hasil ({c1}, {c2})"))
    back, _ = decrypt_block(c1, c2, p, x)
    results.append(("Dekripsi contoh Stinson -> 1299", back == m, f"hasil {back}"))

    ok = all(mod_exp(a, e, n) == pow(a, e, n)
             for a, e, n in ((secrets.randbelow(10**30) + 1, secrets.randbelow(10**20), secrets.randbelow(10**30) + 2)
                             for _ in range(200)))
    results.append(("square-and-multiply sama dengan pow() (200 kasus acak)", ok, ""))

    kp = generate_keys(64)
    msg = "Halo ElGamal! Kriptografi 123 \u2713".encode("utf-8")
    blocks, _ = encrypt_bytes(msg, kp.p, kp.g, kp.y)
    plain, _ = decrypt_bytes(blocks, kp.p, kp.x)
    results.append((f"Round-trip teks, p 64 bit ({len(blocks)} blok)", plain == msg, ""))

    kp = generate_keys_for(256)
    cipher, _ = encrypt_message("hello world ✓", export_public(kp))
    back, _ = decrypt_message(cipher, export_private(kp))
    results.append(("Round-trip pesan dengan kunci Base64 (256 bit)", back == "hello world ✓", ""))
    return results


PALETTE = {
    "@BG": "#050D0A",
    "@FOREST": "#173A33",
    "@MOSS": "#0E2924",
    "@INPUT": "#07130F",
    "@LINE": "#2C5A4E",
    "@EMERALD": "#0F5E4A",
    "@EMERALD_HOVER": "#177A60",
    "@CHAMPAGNE": "#F6F1E9",
    "@SAGE": "#B8C4B2",
    "@GOLD": "#EAB651",
    "@GOLD_HOVER": "#F3C873",
}

QSS = """
QWidget#page { background: @BG; }
QScrollArea { border: none; background: @BG; }
QWidget { color: @CHAMPAGNE; font-size: 13px; }
QFrame#card { background: @FOREST; border: 1px solid @LINE; border-radius: 12px; }
QFrame#goldline { background: @GOLD; border: none; max-height: 1px; min-height: 1px; }
QLabel { background: transparent; }
QLabel#logo { background: @EMERALD; border-radius: 10px; font-size: 22px; }
QLabel#title { font-size: 28px; font-weight: 700; color: @CHAMPAGNE; }
QLabel#stepnum { background: @EMERALD; color: @CHAMPAGNE; border-radius: 13px; font-weight: 700; }
QLabel#stepTitle { font-size: 16px; font-weight: 700; color: @CHAMPAGNE; }
QLabel#stepSub { color: @SAGE; font-size: 12px; }
QLabel#fieldLabel { font-weight: 600; color: @SAGE; }
QLabel#info { background: @MOSS; border: 1px solid @LINE; border-radius: 6px;
              color: @SAGE; padding: 8px 10px; }
QPlainTextEdit, QLineEdit { background: @INPUT; border: 1px solid @LINE; border-radius: 6px;
                            color: @CHAMPAGNE; padding: 4px 6px; selection-background-color: @EMERALD; }
QPlainTextEdit#light { background: @CHAMPAGNE; color: @MOSS; }
QComboBox#keylen { background: @CHAMPAGNE; color: @MOSS; border: 2px solid @EMERALD;
                   border-radius: 6px; padding: 9px 12px; font-size: 14px; }
QComboBox#keylen QAbstractItemView { background: @CHAMPAGNE; color: @MOSS;
                   selection-background-color: @SAGE; selection-color: @MOSS; }
QPushButton { border-radius: 6px; padding: 8px 16px; font-weight: 600; border: none; }
QPushButton#primary { background: @EMERALD; color: @CHAMPAGNE; }
QPushButton#primary:hover { background: @EMERALD_HOVER; }
QPushButton#primary:disabled { background: @MOSS; color: #7C9187; }
QPushButton#ghost { background: @MOSS; color: @CHAMPAGNE; border: 1px solid @LINE; }
QPushButton#ghost:hover { background: @LINE; }
QPushButton#outline { background: transparent; border: 1px solid @GOLD; color: @GOLD; }
QPushButton#outline:hover { background: @MOSS; }
QPushButton#gold { background: @GOLD; color: @MOSS; padding: 5px 13px; font-size: 12px; }
QPushButton#gold:hover { background: @GOLD_HOVER; }
QTreeWidget { background: @INPUT; border: 1px solid @LINE; border-radius: 6px; color: @CHAMPAGNE; }
QTreeWidget::item:selected { background: @MOSS; color: @CHAMPAGNE; }
QStatusBar { background: @BG; color: @SAGE; }
QScrollBar:vertical { background: @BG; width: 10px; }
QScrollBar::handle:vertical { background: @LINE; border-radius: 5px; min-height: 30px; }
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical { height: 0; }
"""
for _token, _color in sorted(PALETTE.items(), key=lambda kv: -len(kv[0])):
    QSS = QSS.replace(_token, _color)

TRACE_HINT = "Jalankan fitur ini untuk melihat jejak langkah demi langkah di sini."


class Job(QThread):
    done = Signal(object)
    failed = Signal(str)

    def __init__(self, fn):
        super().__init__()
        self.fn = fn

    def run(self):
        try:
            self.done.emit(self.fn())
        except ValueError as exc:
            self.failed.emit(str(exc))
        except Exception as exc:  # noqa: BLE001
            self.failed.emit(f"Kesalahan tak terduga: {exc}")


class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Enkripsi ElGamal")
        self.resize(900, 940)
        self.mono = QFontDatabase.systemFont(QFontDatabase.SystemFont.FixedFont)
        self.mono.setPointSize(9)
        self._jobs = []

        page = QWidget()
        page.setObjectName("page")
        outer = QHBoxLayout(page)
        outer.setContentsMargins(16, 20, 16, 28)
        column = QWidget()
        column.setMaximumWidth(820)
        col = QVBoxLayout(column)
        col.setContentsMargins(0, 0, 0, 0)
        col.setSpacing(16)
        outer.addStretch(1)
        outer.addWidget(column, 100)
        outer.addStretch(1)
        outer.setAlignment(column, Qt.AlignmentFlag.AlignTop)

        col.addWidget(self._build_header())
        col.addWidget(self._build_step1())
        col.addWidget(self._build_step2())
        col.addWidget(self._build_step3())
        col.addWidget(self._build_testvector())
        col.addStretch(1)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setWidget(page)
        self.setCentralWidget(scroll)
        self.setStyleSheet(QSS)
        self.statusBar().showMessage("Siap. Pilih mode kunci lalu buat pasangan kunci.")

    def _label(self, text, name=None, wrap=False):
        lab = QLabel(text)
        if name:
            lab.setObjectName(name)
        lab.setWordWrap(wrap)
        return lab

    def _button(self, text, name, slot=None):
        btn = QPushButton(text)
        btn.setObjectName(name)
        btn.setCursor(Qt.CursorShape.PointingHandCursor)
        if slot:
            btn.clicked.connect(slot)
        return btn

    def _area(self, placeholder="", height=90, readonly=False, light=False):
        ed = QPlainTextEdit()
        ed.setPlaceholderText(placeholder)
        ed.setFont(self.mono)
        ed.setFixedHeight(height)
        ed.setReadOnly(readonly)
        ed.setWordWrapMode(QTextOption.WrapMode.WrapAnywhere)
        if light:
            ed.setObjectName("light")
        return ed

    def _line(self, placeholder=""):
        ed = QLineEdit()
        ed.setFont(self.mono)
        ed.setPlaceholderText(placeholder)
        return ed

    def _tools(self, area):
        row = QHBoxLayout()
        row.addWidget(self._button("\U0001F4CB Salin", "gold", lambda: self.copy_text(area)))
        row.addStretch(1)
        return row

    def _card(self, num, title, sub):
        frame = QFrame()
        frame.setObjectName("card")
        lay = QVBoxLayout(frame)
        lay.setContentsMargins(18, 16, 18, 18)
        lay.setSpacing(10)
        head = QHBoxLayout()
        head.setSpacing(12)
        badge = self._label(str(num), "stepnum")
        badge.setFixedSize(26, 26)
        badge.setAlignment(Qt.AlignmentFlag.AlignCenter)
        text = QVBoxLayout()
        text.setSpacing(0)
        text.addWidget(self._label(title, "stepTitle"))
        text.addWidget(self._label(sub, "stepSub", True))
        head.addWidget(badge, 0, Qt.AlignmentFlag.AlignTop)
        head.addLayout(text, 1)
        lay.addLayout(head)
        return frame, lay

    def _trace_box(self, lay):
        hint = self._label(TRACE_HINT, "info", True)
        tree = QTreeWidget()
        tree.setHeaderHidden(True)
        tree.setFont(self.mono)
        tree.setMinimumHeight(260)
        lay.addWidget(self._label("Jejak Langkah demi Langkah", "fieldLabel"))
        lay.addWidget(hint)
        lay.addWidget(tree)
        return hint, tree

    def _build_header(self) -> QWidget:
        w = QWidget()
        lay = QVBoxLayout(w)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(12)
        title = QHBoxLayout()
        title.setSpacing(12)
        logo = self._label("\U0001F512", "logo")
        logo.setFixedSize(44, 44)
        logo.setAlignment(Qt.AlignmentFlag.AlignCenter)
        title.addWidget(logo)
        title.addWidget(self._label("Enkripsi ElGamal", "title"))
        title.addStretch(1)
        lay.addLayout(title)
        line = QFrame()
        line.setObjectName("goldline")
        lay.addWidget(line)
        return w

    def _build_step1(self) -> QFrame:
        frame, lay = self._card(1, "Buat Pasangan Kunci ElGamal",
                                "Buat otomatis, atau masukkan p, g, dan x secara manual")
        self.cb_mode = QComboBox()
        self.cb_mode.setObjectName("keylen")
        self.cb_mode.addItems(["Otomatis (pilih panjang kunci)", "Manual (masukkan p, g, x)"])
        self.cb_mode.currentIndexChanged.connect(self.on_mode_changed)
        lay.addWidget(self.cb_mode)

        self.auto_box = QWidget()
        ab = QVBoxLayout(self.auto_box)
        ab.setContentsMargins(0, 0, 0, 0)
        self.cb_len = QComboBox()
        self.cb_len.setObjectName("keylen")
        for bits, label in KEY_SIZES:
            self.cb_len.addItem(label, bits)
        self.cb_len.setCurrentIndex(2)
        ab.addWidget(self.cb_len)
        lay.addWidget(self.auto_box)

        self.manual_box = QWidget()
        mb = QGridLayout(self.manual_box)
        mb.setContentsMargins(0, 0, 0, 0)
        mb.setHorizontalSpacing(12)
        fields = (("p (bilangan prima)", "key_p", "Bilangan prima p"),
                  ("g", "key_g", "1 < g < p"),
                  ("x (kunci privat)", "key_x", "1 <= x <= p-1"))
        for i, (label, attr, hint) in enumerate(fields):
            ed = self._line(hint)
            setattr(self, attr, ed)
            mb.addWidget(self._label(label, "fieldLabel"), i, 0)
            mb.addWidget(ed, i, 1)
        mb.setColumnStretch(1, 1)
        lay.addWidget(self.manual_box)
        self.manual_box.hide()

        row = QHBoxLayout()
        self.btn_gen = self._button("\U0001F511 Buat Pasangan Kunci", "primary", self.on_generate)
        row.addWidget(self.btn_gen)
        row.addWidget(self._button("↺ Hapus", "ghost", self.on_clear_keys))
        row.addStretch(1)
        lay.addLayout(row)

        grid = QGridLayout()
        grid.setHorizontalSpacing(14)
        self.pub_out = self._area("Kunci publik (Base64)", 100, readonly=True)
        self.priv_out = self._area("Kunci privat (Base64)", 100, readonly=True)
        for c, (label, area) in enumerate((("Kunci Publik", self.pub_out), ("Kunci Privat", self.priv_out))):
            grid.addWidget(self._label(label, "fieldLabel"), 0, c)
            grid.addWidget(area, 1, c)
            grid.addLayout(self._tools(area), 2, c)
        lay.addLayout(grid)
        return frame

    def _build_step2(self) -> QFrame:
        frame, lay = self._card(2, "Enkripsi dengan Kunci Publik",
                                "Enkripsi pesan menggunakan kunci publik ElGamal")
        row = QHBoxLayout()
        row.addWidget(self._button("⟲ Isi otomatis dari Langkah 1", "outline", self.on_autofill_enc))
        row.addStretch(1)
        lay.addLayout(row)
        self.info_enc = self._label("Tempel kunci publik (atau isi otomatis dari Langkah 1), masukkan pesan, "
                                    "lalu klik Enkripsi.", "info", True)
        lay.addWidget(self.info_enc)
        lay.addWidget(self._label("Plainteks (pesan yang akan dienkripsi)", "fieldLabel"))
        self.enc_plain = self._area("Masukkan pesan yang akan dienkripsi...", 80)
        lay.addWidget(self.enc_plain)
        lay.addWidget(self._label("Kunci Publik", "fieldLabel"))
        self.enc_pub = self._area("Tempel kunci publik penerima (Base64)", 100)
        lay.addWidget(self.enc_pub)
        row = QHBoxLayout()
        self.btn_enc = self._button("\U0001F512 Enkripsi", "primary", self.on_encrypt)
        row.addWidget(self.btn_enc)
        row.addWidget(self._button("↺ Hapus", "ghost", self.on_clear_enc))
        row.addStretch(1)
        lay.addLayout(row)
        lay.addWidget(self._label("Cipherteks", "fieldLabel"))
        self.cipher_out = self._area("Cipherteks (Base64) muncul di sini", 110, readonly=True)
        lay.addWidget(self.cipher_out)
        lay.addLayout(self._tools(self.cipher_out))
        self.enc_trace = self._trace_box(lay)
        return frame

    def _build_step3(self) -> QFrame:
        frame, lay = self._card(3, "Dekripsi dengan Kunci Privat",
                                "Pulihkan pesan asli menggunakan kunci privat ElGamal")
        row = QHBoxLayout()
        row.addWidget(self._button("⟲ Isi otomatis dari Langkah 1 && 2", "outline", self.on_autofill_dec))
        row.addStretch(1)
        lay.addLayout(row)
        self.info_dec = self._label("Tempel cipherteks dan kunci privat Anda, lalu klik Dekripsi.",
                                    "info", True)
        lay.addWidget(self.info_dec)
        lay.addWidget(self._label("Cipherteks", "fieldLabel"))
        self.dec_cipher = self._area("Tempel cipherteks (Base64)", 110)
        lay.addWidget(self.dec_cipher)
        lay.addWidget(self._label("Kunci Privat", "fieldLabel"))
        self.dec_priv = self._area("Tempel kunci privat Anda (Base64)", 100)
        lay.addWidget(self.dec_priv)
        row = QHBoxLayout()
        self.btn_dec = self._button("\U0001F513 Dekripsi", "primary", self.on_decrypt)
        row.addWidget(self.btn_dec)
        row.addWidget(self._button("↺ Hapus", "ghost", self.on_clear_dec))
        row.addStretch(1)
        lay.addLayout(row)
        lay.addWidget(self._label("Plainteks Hasil Dekripsi", "fieldLabel"))
        self.dec_out = self._area("", 80, readonly=True, light=True)
        lay.addWidget(self.dec_out)
        lay.addLayout(self._tools(self.dec_out))
        self.dec_trace = self._trace_box(lay)
        return frame

    def _build_testvector(self) -> QFrame:
        frame, lay = self._card(4, "Vektor Uji & Uji Mandiri",
                                "Mode integer: masukkan p, g, x, k, m secara manual untuk dibandingkan dengan vektor uji resmi")
        grid = QGridLayout()
        grid.setHorizontalSpacing(12)
        fields = (("p", "tv_p"), ("g", "tv_g"), ("x (privat)", "tv_x"), ("y (publik, opsional)", "tv_y"),
                  ("k (opsional, kosong = acak)", "tv_k"), ("m (plainteks integer)", "tv_m"),
                  ("Cipherteks (c1,c2)", "tv_c"))
        for i, (label, attr) in enumerate(fields):
            ed = self._line()
            setattr(self, attr, ed)
            grid.addWidget(self._label(label, "fieldLabel"), i, 0)
            grid.addWidget(ed, i, 1)
        grid.setColumnStretch(1, 1)
        lay.addLayout(grid)
        row = QHBoxLayout()
        row.addWidget(self._button("Muat contoh", "outline", self.on_tv_example))
        row.addWidget(self._button("Enkripsi", "primary", self.on_tv_encrypt))
        row.addWidget(self._button("Dekripsi", "primary", self.on_tv_decrypt))
        row.addWidget(self._button("Uji mandiri", "ghost", self.on_selftest))
        row.addStretch(1)
        lay.addLayout(row)
        self.tv_result = self._label("Klik “Muat contoh” untuk menjalankan vektor uji dari buku teks "
                                     "(p=2579, g=2, x=765, k=853, m=1299).", "info", True)
        lay.addWidget(self.tv_result)
        self.tv_trace = self._trace_box(lay)
        return frame

    def show_steps(self, trace, steps, source: str):
        hint, tree = trace
        hint.setText(f"Menampilkan blok pertama dari {source} terakhir.")
        tree.clear()
        bold = QFont(self.mono)
        bold.setBold(True)
        for title, lines in steps:
            item = QTreeWidgetItem([title])
            item.setFont(0, bold)
            for ln in lines:
                item.addChild(QTreeWidgetItem([ln]))
            tree.addTopLevelItem(item)
            item.setExpanded(True)

    def reset_trace(self, trace):
        hint, tree = trace
        hint.setText(TRACE_HINT)
        tree.clear()

    def error(self, msg: str):
        self.statusBar().showMessage("Kesalahan: " + msg)
        QMessageBox.warning(self, "Input tidak valid", msg)

    def copy_text(self, area: QPlainTextEdit):
        text = area.toPlainText()
        if not text:
            self.statusBar().showMessage("Tidak ada yang disalin.")
            return
        QApplication.clipboard().setText(text)
        self.statusBar().showMessage("Disalin ke clipboard.")

    def run_job(self, fn, on_done, button, busy_text):
        button.setEnabled(False)
        self.statusBar().showMessage(busy_text)
        job = Job(fn)

        def finished(result):
            button.setEnabled(True)
            on_done(result)

        def failed(msg):
            button.setEnabled(True)
            self.error(msg)

        job.done.connect(finished)
        job.failed.connect(failed)
        job.finished.connect(lambda: self._jobs.remove(job) if job in self._jobs else None)
        self._jobs.append(job)
        job.start()

    def on_mode_changed(self, index: int):
        manual = index == 1
        self.auto_box.setVisible(not manual)
        self.manual_box.setVisible(manual)

    def on_generate(self):
        def done(kp):
            self.pub_out.setPlainText(export_public(kp))
            self.priv_out.setPlainText(export_private(kp))
            self.statusBar().showMessage(f"Pasangan kunci {kp.p.bit_length()}-bit berhasil dibuat.")

        if self.cb_mode.currentIndex() == 1:
            p, g, x = self.key_p.text(), self.key_g.text(), self.key_x.text()
            self.run_job(lambda: manual_keys(p, g, x), done, self.btn_gen, "Memvalidasi kunci manual ...")
        else:
            bits = self.cb_len.currentData()
            self.run_job(lambda: generate_keys_for(bits), done, self.btn_gen,
                         f"Membuat pasangan kunci {bits}-bit ...")

    def on_clear_keys(self):
        for ed in (self.pub_out, self.priv_out):
            ed.clear()
        for ed in (self.key_p, self.key_g, self.key_x):
            ed.clear()

    def on_autofill_enc(self):
        key = self.pub_out.toPlainText()
        if not key:
            self.info_enc.setText("Belum ada kunci. Buat pasangan kunci di Langkah 1 terlebih dahulu.")
            return
        self.enc_pub.setPlainText(key)
        self.info_enc.setText("Kunci publik terisi otomatis dari Langkah 1. Masukkan pesan lalu klik Enkripsi.")

    def on_encrypt(self):
        plain, pub = self.enc_plain.toPlainText(), self.enc_pub.toPlainText()

        def done(result):
            cipher, steps = result
            self.cipher_out.setPlainText(cipher)
            self.show_steps(self.enc_trace, steps, "enkripsi")
            self.statusBar().showMessage("Enkripsi selesai.")

        self.run_job(lambda: encrypt_message(plain, pub), done, self.btn_enc, "Mengenkripsi ...")

    def on_clear_enc(self):
        for ed in (self.enc_plain, self.enc_pub, self.cipher_out):
            ed.clear()
        self.reset_trace(self.enc_trace)

    def on_autofill_dec(self):
        cipher, priv = self.cipher_out.toPlainText(), self.priv_out.toPlainText()
        if not cipher and not priv:
            self.info_dec.setText("Belum ada yang bisa diisi. Selesaikan Langkah 1 dan 2 terlebih dahulu.")
            return
        self.dec_cipher.setPlainText(cipher)
        self.dec_priv.setPlainText(priv)
        self.info_dec.setText("Cipherteks dan kunci privat terisi otomatis. Klik Dekripsi untuk memulihkan pesan.")

    def on_decrypt(self):
        cipher, priv = self.dec_cipher.toPlainText(), self.dec_priv.toPlainText()

        def done(result):
            plain, steps = result
            self.dec_out.setPlainText(plain)
            self.show_steps(self.dec_trace, steps, "dekripsi")
            self.statusBar().showMessage("Dekripsi selesai.")

        self.run_job(lambda: decrypt_message(cipher, priv), done, self.btn_dec, "Mendekripsi ...")

    def on_clear_dec(self):
        for ed in (self.dec_cipher, self.dec_priv, self.dec_out):
            ed.clear()
        self.reset_trace(self.dec_trace)

    def on_tv_encrypt(self):
        try:
            cipher, steps = encrypt_request(
                MODE_INT, "UTF-8", self.tv_m.text(), self.tv_p.text(), self.tv_g.text(),
                self.tv_x.text(), self.tv_y.text(), self.tv_k.text())
        except ValueError as exc:
            self.error(str(exc))
            return None
        self.tv_c.setText(cipher)
        self.show_steps(self.tv_trace, steps, "enkripsi mode integer")
        self.tv_result.setText(f"Terenkripsi: (c1, c2) = ({cipher})")
        return cipher

    def on_tv_decrypt(self):
        try:
            plain, steps = decrypt_request(
                MODE_INT, "UTF-8", self.tv_c.text(), self.tv_p.text(), self.tv_x.text())
        except ValueError as exc:
            self.error(str(exc))
            return
        self.tv_m.setText(plain)
        self.show_steps(self.tv_trace, steps, "dekripsi mode integer")
        self.tv_result.setText(f"Terdekripsi: m = {plain}")

    def on_tv_example(self):
        ex = EXAMPLE
        for ed, key in ((self.tv_p, "p"), (self.tv_g, "g"), (self.tv_x, "x"), (self.tv_y, "y"),
                        (self.tv_k, "k"), (self.tv_m, "m")):
            ed.setText(ex[key])
        cipher = self.on_tv_encrypt()
        if cipher is not None:
            ok = cipher == ex["cipher"]
            self.tv_result.setText(
                f"Terenkripsi: (c1, c2) = ({cipher}). "
                + (f"SESUAI dengan referensi ({ex['cipher']})." if ok else f"TIDAK SESUAI dengan referensi ({ex['cipher']})."))

    def on_selftest(self):
        self.statusBar().showMessage("Menjalankan uji mandiri ...")
        QApplication.processEvents()
        res = self_test()
        lines = [f"{'LULUS' if ok else 'GAGAL'}  {name}" + (f"  [{d}]" if d else "") for name, ok, d in res]
        self.statusBar().showMessage("Semua uji lulus." if all(r[1] for r in res) else "Beberapa uji gagal.")
        QMessageBox.information(self, "Hasil uji mandiri", "\n".join(lines))


def main():
    app = QApplication(sys.argv)
    win = MainWindow()
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()