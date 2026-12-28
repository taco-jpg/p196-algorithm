def real(path,directory=False):
    path=Path(path).absolute()
    for p in (path,*path.parents):
        need(not stat.S_ISLNK(p.lstat().st_mode),"Redirected ancestry")
    need(path.resolve()==path,"Noncanonical absolute path")
    if directory:
        s=path.lstat()
        need(stat.S_ISDIR(s.st_mode) and (s.st_uid==os.getuid() or
             (path==Path("/tmp") and s.st_uid==0 and bool(s.st_mode & stat.S_ISVTX))),
             "Real owned directory or exact sticky temporary parent required")
    return path
