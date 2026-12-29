function inspectThreeAncestor(source,audit,fixture) {
  const norm=s=>s.replace(/\s+/g," ").trim();
  const headers=[...source.matchAll(/^theorem (\w+)\b([\s\S]*?) := by/gm)].map(m=>({name:m[1],header:m[2]}));
  const blocks=audit.split(/^example\b/m).slice(1);
  const signatures=blocks.map(b=>{const matches=headers.map(h=>({h,m:b.match(new RegExp("\\s:=\\s*"+h.name+"\\b"))})).filter(x=>x.m);if(matches.length!==1)throw Error("Audit application ambiguity");const x=matches[0];return{name:x.h.name,full_header_match:norm(b.slice(0,x.m.index))===norm(x.h.header)};});
  const lit=tag=>{const m=source.match(new RegExp("abbrev "+tag+"[^\\n]*digitsOf (\\d+)"));if(!m)throw Error("Missing numeral");return BigInt(m[1]);};
  const A=lit("dA"),S=lit("dSAlt"),oldS=10024700000000000000000000599474n,Q=57524200000000000000000001341475n;
  const digits=n=>n.toString().split("").reverse().map(Number);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const step=n=>n+reverse(n);
  const pair=n=>{const d=digits(n);return d.map((a,i)=>a+d[d.length-1-i]);};
  const carries=q=>{const c=[0];for(const a of q)c.push(Math.floor((a+c[c.length-1])/10));return c;};
  const update=q=>{const c=carries(q),d=q.map((a,i)=>(a+c[i])%10);if(c[q.length])d.push(c[q.length]);return d.map((a,i)=>a+d[d.length-1-i]);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const qA=pair(A),qS=pair(S),vectors=[...source.matchAll(/List\.ofFn \(fun i : Fin (\d+) => (qA|qSAlt|carry qA|carry qSAlt) i\.val\) = \[([^\]]*)\]/g)].map(m=>{const q=m[2].includes("qSAlt")?qS:qA;const actual=m[2].startsWith("carry")?carries(q):q;const expected=m[3].split(",").map(s=>Number(s.trim()));return {kind:m[2],length:Number(m[1]),actual,expected,match:actual.length===Number(m[1])&&eq(actual,expected)};});
  const history=[];let n=A;for(let k=0;k<=10;k++){history.push({k,n:n.toString(),width:digits(n).length,palindrome:n===reverse(n)});n=step(n);}
  const phase=[{n:A,age:107},{n:S,age:108}].map(x=>({n:x.n.toString(),age:x.age,width:digits(x.n).length,mod9:Number(x.n%9n),mod11:Number(x.n%11n),mod99:Number(x.n%99n),width_bounds:x.age+11<=4*digits(x.n).length&&2*digits(x.n).length<=x.age+7}));
  const sourceNames=[...source.matchAll(/^#print axioms (\w+)$/gm)].map(m=>m[1]);
  const auditNames=[...audit.matchAll(/^#print axioms (?:\w+\.)+(\w+)$/gm)].map(m=>m[1]);
  return {signatures,public_names:headers.map(h=>h.name),endpoint_names_agree:eq(sourceNames,auditNames)&&eq(sourceNames,headers.map(h=>h.name)),steps:[{source:A.toString(),actual:step(A).toString(),expected:S.toString(),match:step(A)===S},{source:S.toString(),actual:step(S).toString(),expected:Q.toString(),match:step(S)===Q}],full_S_pair_word_matches:eq(qS,pair(oldS)),full_transition_maps:[eq(update(qA),qS),eq(update(qS),pair(Q))],vectors,phase,history,first_palindrome:history.find(x=>x.palindrome)?.k,provider_literals_present:fixture.includes(oldS.toString())&&fixture.includes(Q.toString())};
}
