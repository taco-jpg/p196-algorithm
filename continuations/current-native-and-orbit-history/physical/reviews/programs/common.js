return function(H){
 const stable=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]));
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const tuple=e=>e?{mode:e.mode,type:e.type||"blob",sha:e.sha||e.git_blob,bytes:e.type==="tree"?null:e.bytes??e.size??null}:null;
 const typed=(a,b)=>eq(tuple(a),tuple(b)),order=a=>a.slice().sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);
 const normal=a=>order(a.map(x=>({path:x.path,...tuple(x)})));
 function tree(es){const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const v=es.slice().sort((a,b)=>cmp(H.utf8(a.path+(a.type==="tree"?"/":"\0")),H.utf8(b.path+(b.type==="tree"?"/":"\0")))),pieces=[];let n=0;
  for(const e of v){const h=H.utf8(e.mode.replace(/^0+/,"")+" "+e.path+"\0"),s=Uint8Array.from(e.sha.match(/../g).map(x=>parseInt(x,16)));pieces.push(h,s);n+=h.length+s.length;}
  const h=H.utf8("tree "+n+"\0"),b=new Uint8Array(h.length+n);b.set(h);let pos=h.length;for(const p of pieces){b.set(p,pos);pos+=p.length;}return H.sha1(b);
 }
 function resolve(ts,root,path){let sha=root,ps=path.replace(/\/$/,"").split("/");for(let i=0;i<ps.length;i++){const es=ts.get(sha);if(!es)return{unresolved:true,tree:sha};const e=es.find(x=>x.path===ps[i]);if(!e)return null;if(i===ps.length-1)return e;if(e.type!=="tree")return null;sha=e.sha;}return null;}
 function apply(raw,spans){let b=Array.from(H.utf8(raw));for(const s of spans){const d=Array.from(H.utf8(s.delete_utf8)),a=Array.from(H.utf8(s.insert_utf8));if(!eq(b.slice(s.start_byte,s.start_byte+d.length),d))throw Error("Wrong UTF8 span");b=b.slice(0,s.start_byte).concat(a,b.slice(s.start_byte+d.length));}return b;}
 return {eq,pin,tuple,typed,order,normal,tree,resolve,apply};
};