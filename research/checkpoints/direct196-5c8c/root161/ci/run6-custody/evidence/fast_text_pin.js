return function pinExactText(H,s,expectedBytes){
 const b=new Uint8Array(expectedBytes);let i=0;
 const put=x=>{if(i>=b.length)throw Error("UTF8 overflow");b[i++]=x;};
 for(const c of s){const n=c.codePointAt(0);if(n<128)put(n);else if(n<2048){put(192|(n>>>6));put(128|(n&63));}else if(n<65536){if(n>=55296&&n<=57343)throw Error("Isolated surrogate");put(224|(n>>>12));put(128|((n>>>6)&63));put(128|(n&63));}else{put(240|(n>>>18));put(128|((n>>>12)&63));put(128|((n>>>6)&63));put(128|(n&63));}}
 if(i!==expectedBytes)throw Error("UTF8 length differs");
 const head=H.utf8("blob "+b.length+String.fromCharCode(0)),joined=new Uint8Array(head.length+b.length);joined.set(head);joined.set(b,head.length);
 return {bytes:b.length,sha256:H.sha256(b),git_blob:H.sha1(joined)};
};