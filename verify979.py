"""Compatibility entry point for the standalone exact checker."""
from pathlib import Path
import runpy
import sys

if __name__ == '__main__':
    here = Path(__file__).resolve().parent / 'verification'
    sys.path.insert(0, str(here))
    runpy.run_path(str(here / 'check.py'), run_name='__main__')
