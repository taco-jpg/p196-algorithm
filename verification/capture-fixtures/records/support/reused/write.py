def write(path,raw,mode=0o600):
    path=Path(path).absolute(); real(path.parent,True)
    with os.fdopen(os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,mode),"wb") as f:
        os.fchmod(f.fileno(),mode)
        f.write(raw); f.flush(); os.fsync(f.fileno())
    need(read(path,max(len(raw),1))==raw,"Literal file readback differs")
    return {"path":str(path),**pin(raw),"filesystem_mode":mode}
