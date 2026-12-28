def relative(name):
    p=PurePosixPath(name)
    need(name and str(p)==name and not p.is_absolute() and "\\" not in name and "\0" not in name
         and all(x not in ("",".","..") for x in name.split("/")),"Unsafe relative path")
    return name
