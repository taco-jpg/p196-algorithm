def fetch_exact_native49_controller_raw(pin):
    assert set(pin) == {"git_blob", "bytes", "sha256"}
    assert isinstance(pin["git_blob"], str) and len(pin["git_blob"]) == 40
    assert all(c in "0123456789abcdef" for c in pin["git_blob"])
    assert isinstance(pin["sha256"], str) and len(pin["sha256"]) == 64
    assert all(c in "0123456789abcdef" for c in pin["sha256"])
    assert type(pin["bytes"]) is int and 0 < pin["bytes"] <= 3145728
    req = urllib.request.Request(
        "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/" + pin["git_blob"],
        headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                 "Accept": "application/vnd.github.raw+json",
                 "User-Agent": "p196-finite196-native49-bootstrap"})
    with urllib.request.urlopen(req, timeout=60) as response:
        raw = response.read(3145729)
    assert len(raw) <= 3145728
    actual = {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
              "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    assert actual == pin
    return raw, actual
