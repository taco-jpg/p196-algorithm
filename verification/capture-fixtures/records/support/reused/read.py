def read(path,limit=MAX_INPUT):
    path=real(path); before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid==os.getuid() and before.st_size<=limit,
         "Owned bounded regular file required")
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as f:
        need(stamp(os.fstat(f.fileno()))==stamp(before),"Opened input changed")
        raw=f.read(limit+1)
        need(len(raw)<=limit and stamp(os.fstat(f.fileno()))==stamp(before),"Input changed or exceeded limit")
    need(stamp(path.lstat())==stamp(before),"Input changed after read")
    return raw
