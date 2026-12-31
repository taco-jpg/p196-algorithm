
function utf8(s){const o=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function sha256(s){const b=utf8(s),len=b.length,K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(len/0x20000000),lo=(len*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)b.push((lo>>>(i*8))&255);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<b.length;off+=64){const w=new Array(64);for(let i=0;i<16;i++)w[i]=(b[off+i*4]<<24)|(b[off+i*4+1]<<16)|(b[off+i*4+2]<<8)|b[off+i*4+3];for(let i=16;i<64;i++){const s0=rr(w[i-15],7)^rr(w[i-15],18)^(w[i-15]>>>3),s1=rr(w[i-2],17)^rr(w[i-2],19)^(w[i-2]>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const S1=rr(f,6)^rr(f,11)^rr(f,25),ch=(f&g)^(~f&h),t1=(j+S1+ch+K[i]+w[i])|0,S0=rr(a,2)^rr(a,13)^rr(a,22),maj=(a&c)^(a&d)^(c&d),t2=(S0+maj)|0;j=h;h=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}H=H.map((x,i)=>(x+[a,c,d,e,f,g,h,j][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function pin(s){return {bytes:utf8(s).length,sha256:sha256(s)};}


function runAuthorChecks(i) {
 const checks=[], add=(name,ok)=>checks.push({name,ok:!!ok});
 const norm=s=>s.replace(/\b_(hL|hd|hp|old|vbit|room|can|head)\b/g,"$1").replace(/\s+/g,"");
 function splitHeader(h){const r=h.slice(h.indexOf("\n")+1).trim();let depth=0,cut=-1;for(let j=0;j<r.length;j++){if(r[j]==="(")depth++;if(r[j]===")")depth--;if(r[j]===":"&&depth===0){cut=j;break;}}if(cut<0)throw Error("header return");return{params:r.slice(0,cut).trim(),result:r.slice(cut+1).trim()};}
 const publicName=x=>x.module.slice("P196.".length)+"."+x.name;
 for(const tag of ["core","thin"]){
  for(const kind of ["sources","audits"]){const p=pin(i[kind][tag]),expected=(kind==="sources"?i.source_pins:i.audit_pins)[tag];add(tag+":"+kind+" complete identity",p.bytes===expected.bytes&&p.sha256===expected.sha256);}
  const src=i.sources[tag];
  add(tag+": no admissions/custom axioms",!/(^|\n)\s*(axiom|opaque)\b|\b(sorry|admit|native_decide|unsafe)\b/.test(src));
  add(tag+": no unsupported by_contra",!src.includes("by_contra"));
  add(tag+": strict local options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 }
 for(const t of i.public_types.theorems){
  const tag=t.module.endsWith("Impossible")?"core":"thin";
  const p=splitHeader(t.header);
  const expected="∀ "+p.params+", "+p.result;
  const ex=[...i.audits[tag].matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*([A-Za-z0-9_.]+)/g)].find(x=>x[2]===publicName(t));
  add(t.name+": full typed audit",!!ex&&norm(ex[1])===norm(expected));
  add(t.name+": exact public header in source",i.sources[tag].includes(t.header+" := by"));
  add(t.name+": source axiom print",i.sources[tag].includes("#print axioms "+publicName(t)));
  add(t.name+": audit axiom print",i.audits[tag].includes("#print axioms "+publicName(t)));
 }
 const inv=i.definition_inverse;
 for(const op of inv.operations){
  let recovered=inv.selected_bodies[op.selected];
  if(op.remove_suffix){add(op.selected+": unique appended field",recovered.split(op.remove_suffix).length===2);recovered=recovered.replace(op.remove_suffix,"").replace(...op.rename);}
  if(op.replacements)for(const pair of op.replacements)recovered=recovered.replace(...pair);
  add(op.selected+": full parent inverse",recovered===inv.original_bodies[op.original]);
  add(op.selected+": source full body",i.sources.thin.includes(inv.selected_bodies[op.selected]));
  const body=inv.selected_bodies[op.selected].split(" : Prop :=")[1].trim();
  add(op.selected+": complete rfl audit body",i.audits.thin.includes("("+body+") := by rfl"));
  add(op.selected+": anonymous full signature audit",i.audits.thin.includes("#check ("+op.selected+" : Nat →"));
  add(op.selected+": both axiom prints",i.sources.thin.includes("#print axioms Direct196Overflow.BSixNineEdgeFourthReturn."+op.selected)&&i.audits.thin.includes("#print axioms Direct196Overflow.BSixNineEdgeFourthReturn."+op.selected));
 }
 add("core: seven direct non-nine inverse applications",(i.sources.core.match(/nongrowing_inverse_unique [0-9]+ /g)||[]).length===7);
 add("core: existing nine boundary API once",(i.sources.core.match(/nine_zero_ports a1 z1/g)||[]).length===1);
 add("core: accepted894 growth bound once",(i.sources.core.match(/five_family_eight_nine_four_growing_upper 14 s h/g)||[]).length===1);
 add("core: accepted4412 growth obstruction once",(i.sources.core.match(/five_family_four_four_twelve_growing_impossible 6/g)||[]).length===1);
 add("core: accepted2263 endpoint once",(i.sources.core.match(/exact actual_five_family_two_two_six_three_impossible/g)||[]).length===1);
 add("core: exactly two same-row actual calls",(i.sources.core.match(/actual_nongrowing_four_relation (t L 8 9 4 14 d|\(t-1\) K 4 4 12 6 e)/g)||[]).length===2);
 add("core: no age or fourth-independent entry guard",i.public_types.theorems[0].header.includes("(hL : 5≤L)")&&!i.public_types.theorems[0].header.includes("≤t"));
 add("thin: no actual row reselection",!i.sources.thin.includes("previous_columns")&&!i.sources.thin.includes("actual_nongrowing_four_relation"));
 add("thin: accepted edge return once",(i.sources.thin.match(/BSixNineEdgeReturn\.previous_six_nine_eleven_or_twelve\s+t n v d vbit room can head/g)||[]).length===1);
 add("thin: supplied old predicate retained whole",i.sources.thin.includes("exact ⟨old,strengthen_six t n v d old⟩"));
 add("thin: both neutral9 arms before exclusion",i.sources.thin.includes("(x=9 ∧ a=0 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1)"));
 add("thin: same actual forbidden row",i.sources.thin.includes("(t-1) R r roomR canR forbidden"));
 add("thin: actual fourth cut from supplied row",i.sources.thin.includes("accepted894FourteenNongrowingNextCut q R 3 0 1\n      zero selected.2.1 selected.2.2"));
 add("thin: four supplied tuples",["strengthen_sixteen","strengthen_seven","strengthen_fifteen","strengthen_six"].every(n=>i.sources.thin.includes("private theorem "+n+"\n"))&&(i.sources.thin.match(/⟩ := old/g)||[]).length===4);
 for(const [name,body] of Object.entries(i.provenance.private_aliases.exact_donor_declarations)){
  add("alias "+name+": exact donor declaration retained",i.supplier_sources.fifteen.includes(body.trimEnd()));
  add("alias "+name+": direct exact private name",i.sources.thin.includes("mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn\n    `Direct196Overflow.BFifteenTwelveNineReturn."+name+")"));
  add("alias "+name+": no copied utility proof",!i.sources.thin.includes(body.trimEnd()));
 }
 const oldStart=i.edge_source.indexOf("theorem previous_six_nine_eleven_or_twelve\n");
 const oldEnd=i.edge_source.indexOf(" := by",oldStart);
 const oldP=splitHeader(i.edge_source.slice(oldStart,oldEnd)),newP=splitHeader(i.public_types.theorems[2].header);
 add("original entry parameters unchanged",norm(oldP.params)===norm(newP.params));
 add("recorded draft recovered exactly",pin(i.sources.thin).bytes===i.recovery.thin_expected_pre_reset_bytes&&pin(i.sources.thin).sha256===i.recovery.thin_expected_pre_reset_sha256);
 const ps=i.plan.providers;
 add("combined135/137",Object.keys(ps).length===135&&i.plan.p196_graph_nodes===137);
 add("core108/109 Std only",i.plan.per_target["P196.Direct196Overflow.BEightNineFourFourteenImpossible"].provider_names.length===108&&JSON.stringify(i.plan.per_target["P196.Direct196Overflow.BEightNineFourFourteenImpossible"].standard_roots)===JSON.stringify(["Std"]));
 for(const [name,row] of Object.entries(i.original_edge_plan.providers))add(name+": inherited whole provider record literal",JSON.stringify(row)===JSON.stringify(ps[name]));
 for(const row of i.cp_bindings.rows){
  const p=ps[row.module];add(row.module+": original3 authority literal",JSON.stringify(p.authority.original_record)===JSON.stringify(row)&&row.status==="PASSED_ALL_THREE_NATIVE_STAGES");
 }
 add("actual accepted edge four-gate outcome",i.edge_outcome.status==="SCOPED_RESEARCH_ACCEPTANCE"&&i.edge_outcome.actions.length===4&&i.edge_outcome.actions.every(x=>x.status==="passed"&&x.exit_code===0&&!x.wall_timeout));
 add("accepted edge source/audit exact",i.edge_outcome.source.sha256===pin(i.edge_source).sha256&&i.edge_outcome.source.sha256===ps[i.edge_outcome.module].source.sha256);
 const count=checks.filter(x=>x.ok).length;
 return{schema:"p196.89414.author-checks.v1",status:count===checks.length?"PASS_SOURCE_ONLY_STATIC_CHECKS":"FAILED",passed:count,failed:checks.length-count,checks,native_actions:0,original_transition_queries:0,provider_rebuilds:0,provider_replays:0,provider_object_reads:0,provider_restorations:0,independent_peer:"PENDING",new_target_native:"UNATTEMPTED"};
}
