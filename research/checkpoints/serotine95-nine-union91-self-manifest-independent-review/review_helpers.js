function reviewHelpers(H) {
  function stable(v) { if (Array.isArray(v)) return "["+v.map(stable).join(",")+"]"; if (v && typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}"; return JSON.stringify(v); }
  function same(a,b) { return stable(a)===stable(b); }
  function blocks(s) { const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b[^\n]*\n/gm)]; if(!m.length)throw Error("No complete Python top-level blocks"); return {preamble:s.slice(0,m[0].index),list:m.map((x,i)=>({name:x[1],body:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}))}; }
  function once(s,a,b) { const at=s.indexOf(a); if(at<0||s.indexOf(a,at+a.length)>=0)throw Error("Exact frame does not occur once"); return s.slice(0,at)+b+s.slice(at+a.length); }
  function leaves(a,b,path="$",ap=true,bp=true) { if(ap&&bp&&same(a,b))return []; const ao=a&&typeof a==="object",bo=b&&typeof b==="object"; if(ap&&bp&&ao&&bo&&Array.isArray(a)===Array.isArray(b)){return [...new Set([...Object.keys(a),...Object.keys(b)])].sort().flatMap(k=>leaves(a[k],b[k],path+"."+k,Object.hasOwn(a,k),Object.hasOwn(b,k)));} const r={path,before_present:ap,after_present:bp}; if(ap)r.before=a;if(bp)r.after=b;return [r]; }
  function pin(f) {const p=H(f.text);return p.bytes===f.bytes&&p.sha256===f.sha256&&p.git_blob===f.git_blob;}
  function bodyOrigin(f) {return {commit:f.commit,path:f.path,bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob};}
  return {stable,same,blocks,once,leaves,pin,bodyOrigin};
}
