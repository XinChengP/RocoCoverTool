@echo off
setlocal
cd /d "%~dp0"
python.exe "RocoCoverTool.py"
echo.
pause
