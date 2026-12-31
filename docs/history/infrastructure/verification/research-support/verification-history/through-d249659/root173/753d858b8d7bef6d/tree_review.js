
return function checkTrees(input,H){
 function concat(xs){const out=new Uint8Array(xs.reduce((s,x)=>s+x.length,0));let at=0;for(const x of xs){out.set(x,at);at+=x.length;}return out;}
 function hex(s){return Uint8Array.from(s.match(/../g).map(x=>parseInt(x,16)));}
 function treeHash(j){
  const sorted=[...j.tree].sort((a,b)=>{const x=H.utf8(a.path+(a.type==="tree"?"/":"")),y=H.utf8(b.path+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;});
  const payload=concat(sorted.map(e=>concat([H.utf8(e.mode.replace(/^0+/,"")+" "+e.path+"\0"),hex(e.sha)])));
  return H.sha1(concat([H.utf8("tree "+payload.length+"\0"),payload]));
 }
 const checks=[];
 for(const [pin,x]of Object.entries(input)){
  const j=JSON.parse(x.body),actual=treeHash(j);
  checks.push({tree:pin,computed:actual,pass:j.sha===pin&&!j.truncated&&actual===pin,entries:j.tree.length});
 }
 return {schema:"p196.independent-git-tree-identity-check.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Only already-fetched Git tree metadata is reconstructed and hashed. No file payload or object carrier acquisition, no ref action."};
};