return function(H,SOURCEraw,externalRawByExactRole){
 const expected={"bytes":596192,"sha256":"2a6fb4665e456720efcc67f6a083fe2a800f8176eb79623e345df853c38e7140","git_blob":"d1e70a6d1c4d819d5092bb82d1e074b40f9ce7df"};
 const p=H.pin(SOURCEraw);
 if(p.git_blob!==expected.git_blob||p.bytes!==expected.bytes||p.sha256!==expected.sha256)throw Error("Exact current shared-native SOURCE required");
 const S=JSON.parse(SOURCEraw),r=S.records.checker,q=H.pin(r.complete_utf8);
 if(q.git_blob!==r.identity.git_blob||q.bytes!==r.identity.bytes||q.sha256!==r.identity.sha256)throw Error("Whole current checker identity");
 return new Function(r.complete_utf8)()(H,SOURCEraw,externalRawByExactRole);
};
