(function(entries,H){
 const xs=entries.map(x=>({path:x.path,mode:x.mode==="040000"?"40000":x.mode,type:x.type,sha:x.sha})).sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const chunks=[];let len=0;for(const e of xs){const a=H.utf8(e.mode+" "+e.path+"\0"),b=new Uint8Array(e.sha.match(/../g).map(x=>parseInt(x,16)));chunks.push(a,b);len+=a.length+b.length;}
 const head=H.utf8("tree "+len+"\0"),raw=new Uint8Array(head.length+len);raw.set(head);let at=head.length;for(const b of chunks){raw.set(b,at);at+=b.length;}
 return {sha:H.sha1(raw),entries:xs.map(x=>({...x,mode:x.mode==="40000"?"040000":x.mode})),entry_count:xs.length};
})