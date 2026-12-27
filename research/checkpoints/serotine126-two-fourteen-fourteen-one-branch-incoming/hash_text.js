function hashText(text) {
 const bytes=Uint8Array.from(unescape(encodeURIComponent(text)),c=>c.charCodeAt(0));
 const sha=D.create("sha256"),git=D.gitCreate(bytes.length);
 D.update(sha,bytes);D.update(git,bytes);
 return {bytes:bytes.length,sha256:D.finish(sha),git_blob:D.finish(git)};
}


