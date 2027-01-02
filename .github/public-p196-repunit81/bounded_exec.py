#!/usr/bin/env python3
"""Apply the exact selected process envelope, then exec the selected argv once."""
import os
from pathlib import Path
import resource
import sys

LIMITS = {"address_space_bytes":8589934592,"cpu_seconds":1200,"stack_bytes":67108864,
          "open_files":128,"file_size_bytes":2147483648,"core_bytes":0}
def apply():
    for kind,value in [(resource.RLIMIT_AS,LIMITS["address_space_bytes"]),
                       (resource.RLIMIT_CPU,LIMITS["cpu_seconds"]),
                       (resource.RLIMIT_STACK,LIMITS["stack_bytes"]),
                       (resource.RLIMIT_NOFILE,LIMITS["open_files"]),
                       (resource.RLIMIT_FSIZE,LIMITS["file_size_bytes"]),
                       (resource.RLIMIT_CORE,LIMITS["core_bytes"])]:
        resource.setrlimit(kind,(value,value))
def main():
    if len(sys.argv)<3 or sys.argv[1]!="--":
        raise ValueError("EXACT_EXEC_DELIMITER")
    target=Path(sys.argv[2])
    if not target.is_absolute() or not target.is_file() or target.is_symlink():
        raise ValueError("ORDINARY_SELECTED_EXECUTABLE")
    apply()
    os.execve(str(target),sys.argv[2:],dict(os.environ))
if __name__=="__main__":
    main()
