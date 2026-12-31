function inspectControlWindow(I,H){
 const checks=[];const need=(v,n)=>{checks.push({name:n,pass:!!v});if(!v)throw Error(n);};
 const by={};for(const f of I.files){const p=H.pin(f.body);need(p.git_blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256,"source:"+f.module);by[f.module]=f.body;}
 const c=by["P196.Direct196Nongrowth.IncomingFourControl"];
 need(c.includes("def repetitionFactor : Nat := 1 + 10 ^ 7 + 10 ^ 14 + 10 ^ 21 + 10 ^ 28"),"literal repetition definition");
 const block=c.match(/def traceCoefficient : Nat → Nat\n([\s\S]*?)\n\ndef repetitionFactor/);need(!!block,"trace coefficient declaration");
 const coeffs=[...block[1].matchAll(/\| (?:\d+|_) => (\d+)/g)].map(m=>BigInt(m[1]));
 need(coeffs.length===6,"six retained coefficients");
 need(c.includes("orbit wideSeed k = traceCoefficient k * repetitionFactor"),"accepted trace interface retained");
 const base="P196.Agent124ForwardInvariant.";const decls={};
 for(const n of ["A124W3Tree","A124W3Data000","A124W3Data001"])for(const m of by[base+n].matchAll(/^def (\w+) : CodeTree := (.+)$/gm))decls[m[1]]=m[2];
 need(Object.keys(decls).length===17,"literal fset and sixteen leaf declarations");
 const memo={};function parse(name){
  if(Object.hasOwn(memo,name))return memo[name];need(Object.hasOwn(decls,name),"tree reference:"+name);
  const s=decls[name],tok=s.match(/\.node|\.empty|\(|\)|[0-9]+|[A-Za-z][A-Za-z0-9_]*/g)||[];
  need(tok.join("")===s.replace(/\s/g,""),"tree lexical cover:"+name);let i=0;
  function go(){if(tok[i]==="("){i++;const n=go();need(tok[i++]===")","tree close");return n;}
   if(tok[i]===".empty"){i++;return null;}
   if(tok[i]===".node"){i++;const key=Number(tok[i++]),rank=Number(tok[i++]);need(Number.isSafeInteger(key)&&Number.isSafeInteger(rank),"natural fields");return{key,rank,left:go(),right:go()};}
   const ref=tok[i++];need(/^leaf\d+$/.test(ref),"leaf reference");return{ref};}
  const r=go();need(i===tok.length,"whole declaration:"+name);memo[name]=r;return r;}
 function lookup(word){const key=word.reduce((a,d)=>19*a+d,1),path=[];let t=parse("fset");
  while(t){if(t.ref){path.push(t.ref);t=parse(t.ref);continue;}path.push(t.key);if(key===t.key)return{key,some:t.rank,path};t=key<t.key?t.left:t.right;}
  return{key,some:null,path};}
 const factor=1n+10n**7n+10n**14n+10n**21n+10n**28n;
 const rows=coeffs.slice(0,5).map((a,k)=>{const value=a*factor,digits=value.toString().split("").map(Number).reverse(),L=k===0?34:35;
  need(digits.length===L,"retained canonical width:"+k);
  const prefix=[0,1,2].map(i=>digits[i]+digits[L-1-i]);
  return{control_clock:k,comparison_actual196_clock:112+k,value:value.toString(),width:L,prefix,lookup:lookup(prefix)};});
 return{schema:"p196.incoming-control-five-literal-lookups.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,rows,
 qualification:"Five exact lookups in the existing tree. Numeric values use the accepted wide_trace formula; no orbit, transition closure, Lean certificate, or provider proof is evaluated.",
 actual196_membership_claim:false,negative_lookup_is_computational_only:true,original_proof_replay:0};
}