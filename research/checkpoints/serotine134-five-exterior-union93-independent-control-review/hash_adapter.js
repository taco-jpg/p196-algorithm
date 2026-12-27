function makeHash(digest,hash){const D=new Function(digest+'\nreturn makeStreamingDigests;')()(),fn=new Function('D',hash+'\nreturn hashText;')(D),cache=new Map();return t=>{if(!cache.has(t))cache.set(t,fn(t));return cache.get(t);};}

