def get_blob(pin):
    key=pin["git_blob"]
    if key in BLOB_CACHE:
        return check(BLOB_CACHE[key],pin,"Cached Git payload")
    data=checkout_blob(pin)
    require(data is not None,"Required pinned blob is absent from local checkout: "+key)
    return remember_blob(key,data)
