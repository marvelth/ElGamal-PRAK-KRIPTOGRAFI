# Cara Menjalankan Program:

## 1. Jalankan:

```powershell
py -m venv .venv
```

Perintah ini membuat lingkungan Python khusus untuk proyek di folder `.venv`.

```powershell
.\.venv\Scripts\Activate.ps1
```

```powershell
python -m pip install --upgrade pip
python -m pip install PySide6
```

Perintah di atas menginstall PySide6, yaitu paket yang dibutuhkan aplikasi. Koneksi internet diperlukan saat pemasangan.

## 2. Jalankan program

Di terminal yang sama, ketik:

```powershell
python app_pyside.py
```