def fresh_dir(path):
    path=Path(path).absolute(); real(path.parent,True)
    need(not path.exists() and not path.is_symlink(),"Fresh directory required")
    path.mkdir(mode=0o700)
    return real(path,True)
