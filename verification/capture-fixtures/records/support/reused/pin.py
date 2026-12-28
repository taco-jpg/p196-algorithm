def pin(raw):
    gh=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"); gh.update(raw)
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":gh.hexdigest()}
