"use strict";
function checkNineFourteen(I,H){
 const checks=[],C=(name,value)=>checks.push({name,pass:!!value}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 for(const [key,P]of Object.entries(I.packets)){
  const A=P.api,s=P.source,a=P.audit;
  C(key+":source authority",P.source_origin.commit===P.core.sha&&pin(H(s),P.source_origin));
  C(key+":audit authority",pin(H(a),P.audit_origin)&&/^[a-f0-9]{40}$/.test(P.audit_origin.commit));
  C(key+":one accepted import",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  C(key+":no unsupported tactic or placeholder",!/\b(?:sorry|admit|by_contra|native_decide|unsafe)\b/.test(s)&&!/^axiom /m.test(s));
  const pub=[...s.matchAll(/^theorem ([^\s:(]+)([\s\S]*?):= by/gm)],ex=[...a.matchAll(/^example([\s\S]*?):= by\n  exact ([^\n]+)\n/gm)];
  C(key+":endpoint counts",pub.length===A.endpoints.length&&ex.length===A.endpoints.length&&A.explicit_imported_types===A.endpoints.length);
  const names=pub.map(x=>A.module+"."+x[1]);C(key+":endpoint order",same(names,A.endpoints));
  C(key+":source diagnostics",same(s.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+n)));
  C(key+":audit diagnostics",same(a.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+n)));
  for(let i=0;i<pub.length;i++){const n=names[i],raw=pub[i][2];
   C(key+":raw public:"+n,A.raw_public_types[n]===raw);
   C(key+":raw expanded:"+n,A.raw_expanded_types[n]===raw);
   C(key+":full maps:"+n,A.full_public_types[n]===raw.trim()&&A.full_expanded_types[n]===raw.trim());
   C(key+":audit type:"+n,ex[i][1]===raw);
   C(key+":audit call:"+n,ex[i][2]===n+" "+A.argument_order[n].join(" "));
   C(key+":caller count:"+n,A.explicit_argument_counts[n]===A.argument_order[n].length);
  }
 }
 const Q=I.packets.cut,R=I.packets.port;
 C("cut exact suffix forward",Q.base_source+Q.adapter.literal_suffix===Q.source);
 C("cut exact suffix inverse",Q.source.slice(0,-Q.adapter.literal_suffix.length)===Q.base_source);
 C("cut suffix710",H(Q.adapter.literal_suffix).bytes===710&&pin(H(Q.adapter.literal_suffix),Q.adapter.suffix_pin));
 C("cut all39 declarations unchanged",[...Q.source.matchAll(/^(?:private )?(?:def|theorem) /gm)].length===39&&Q.source.slice(0,Q.base_source.length)===Q.base_source);
 C("cut audit remains1f3",Q.audit_origin.commit==="1f3dfb70135fce9970965d9b5605928cfbe9f95b");
 let p=R.unprinted_source+R.adapter.literal_suffix;C("port diagnostic predecessor",p===R.pre_repair_source);
 for(const f of R.repair.patches){C("port wrapper occurrence:"+f.declaration,p.split(f.before).length===2);p=p.replace(f.before,f.after);}
 C("port full wrapper forward",p===R.source);
 for(const f of [...R.repair.patches].reverse())p=p.replace(f.after,f.before);
 C("port full wrapper inverse",p===R.pre_repair_source&&p.slice(0,-R.adapter.literal_suffix.length)===R.unprinted_source);
 C("port three wrappers207",R.repair.patches.length===3&&H(R.source).bytes-H(R.pre_repair_source).bytes===207);
 C("port suffix387",H(R.adapter.literal_suffix).bytes===387);
 const headers=s=>[...s.matchAll(/^(?:private )?(?:def|theorem) ([^\s:(]+)([\s\S]*?):=/gm)].map(x=>x[0]);
 C("port42 headers unchanged",headers(R.source).length===42&&same(headers(R.source),headers(R.unprinted_source)));
 const pubBlocks=s=>{const m=[...s.matchAll(/^theorem /gm)];return m.map((x,i)=>s.slice(x.index,i+1<m.length?m[i+1].index:s.indexOf("\nend ",x.index)).trimEnd());};
 C("port3 public proofs literal",same(pubBlocks(R.source),pubBlocks(R.unprinted_source)));
 C("port27 private templates",Object.keys(R.literal_blocks).length===27);
 for(const[n,b]of Object.entries(R.literal_blocks)){
  C("port literal donor:"+n,Q.base_source.includes(b.trimEnd()));
  C("port literal current:"+n,R.source.includes(b.trimEnd()));
 }
 C("port corrected mathematical role",R.dependencies.mathematical_parent.role.includes("a=0,v=1")&&R.dependencies.mathematical_parent.role.includes("both b"));
 C("port actual clock chain",["(orbit 196 (k-1)) p W","(orbit 196 (k-2)) q W","(orbit 196 (k-3)) r W","(orbit 196 (k-4)) s L"].every(t=>R.api.raw_public_types[R.api.endpoints[1]].includes(t)));
 C("port all4 joins",R.chain_fields.filter(x=>x[1].startsWith("hjoin")).length===4);
 C("port all8 carry vectors",R.chain_fields.filter(x=>x[1].startsWith("hlow")||x[1].startsWith("hhigh")).length===8);
 C("port exact width guard",R.source.includes("L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8")&&R.source.includes("change carry p 4 = 0 at hh4"));
 C("port residual b explicit",R.api.raw_public_types[R.api.endpoints[1]].includes("∃ L b : Nat")&&R.api.raw_public_types[R.api.endpoints[1]].includes("[10,3+9*b,11,9]"));
 C("port audit remains7b0",R.audit_origin.commit==="7b0d371e070cbe88b1c4a05195a33489154e3266");
 return {schema:"p196-two-nine-fourteen-source-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Current author source/API and exact adapter checks only. No old author suite, scalar census or Lean native proof is replayed."};
}
module.exports={checkNineFourteen};
