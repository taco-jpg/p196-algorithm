"use strict";
function verifySeventeenMaskCoverPeer(x) {
 const U=Function(x.utility.body+"\nreturn P196RawDataBytes;")(),id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 const ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},s=x.source.raw,a=x.audit.raw,h=x.full_header;
 ck("utility whole identity",eq(id(x.utility.body),x.utility.identity));
 ck("selected whole generic",eq(id(s),x.source.identity)&&x.source.identity.computed_git_blob==="749dad0deacc4385fa17298a6395ffa83d19ee8f");
 ck("selected whole audit",eq(id(a),x.audit.identity)&&x.audit.identity.computed_git_blob==="4b1f99f340980748ef0ec76ac0a66a6d400b20d2");
 ck("whole Foundation source",eq(id(x.foundation.body),x.foundation.identity)&&x.foundation.identity.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("only Foundation imported",eq([...s.matchAll(/^import (.*)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("whole public header",s.includes(h+" := by"));
 const imported=h.replace(/^theorem \S+/,"theorem full_type");
 ck("whole imported full15 header",a.includes(imported+" :=\n"));
 let args=[],p=h.indexOf("\n")+1;for(;;){while(p<h.length&&/\s/.test(h[p]))p++;if(h[p]!=="(")break;let start=++p,d=1;for(;d&&p<h.length;p++){if(h[p]==="(")d++;if(h[p]===")")d--;}args.push(...h.slice(start,p-1).split(":")[0].trim().split(/\s+/));}
 const expected=["sa","sb","sc","sd","se","sf","hsa","hsb","hsc","hsd","hse","hsf","hearly","htail","hdouble"];
 ck("exact15 argument names/order",eq(args,expected)&&eq(x.arguments,expected));
 ck("complete imported application",a.includes("retained_six_bits_seventeen_mask_cover "+expected.join(" ")));
 ck("same actual sa zero",h.includes("(hsa : sa = 0)"));
 for(const bit of ["sb","sc","sd","se","sf"])ck("actual bit bound "+bit,h.includes("("+("h"+bit)+" : "+bit+" ≤ 1)"));
 ck("early conditional exact",h.includes("(hearly : sb = 1 → sc = 0 ∧ sd = 0)"));
 ck("tail conditional exact",h.includes("(htail : sb = 0 → sc = 0 → sd = 0 → se + sf ≤ 1)"));
 ck("double conditional exact",h.includes("(hdouble : sc = 1 → sd = 1 → sb = 0 ∧ se = 0)"));
 const values=[...h.matchAll(/sa \+ 2\*sb \+ 4\*sc \+ 8\*sd \+ 16\*se \+ 32\*sf = (\d+)/g)].map(m=>Number(m[1]));
 const expectedValues=[0,2,4,8,12,16,18,20,24,32,34,36,40,44,50,52,56];
 ck("exact ordered17 result",eq(values,expectedValues)&&eq(x.values,expectedValues));
 ck("source prints public axioms",s.includes("#print axioms retained_six_bits_seventeen_mask_cover"));
 ck("audit prints its full application",a.includes("#print axioms full_type"));
 ck("Std proof forms only",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s));
 ck("one public declaration",([...s.matchAll(/^theorem /gm)]).length===1);
 ck("exact branch0 tail use",s.includes("have hsum := htail hb hc hd"));
 ck("exact double branch",s.includes("obtain ⟨hb0,he0⟩ := hdouble hc1 hd1"));
 ck("exact early branch",s.includes("obtain ⟨hc0,hd0⟩ := hearly hb1"));
 ck("two final bit splits",s.includes("have eCases : se = 0 ∨ se = 1 := by omega")&&s.includes("have fCases : sf = 0 ∨ sf = 1 := by omega"));
 ck("five guarded leaf branches",(s.match(/clear hearly htail hdouble/g)||[]).length===5);
 const cases=[
 {sb:0,sc:0,sd:0,ef:[[0,0],[1,0],[0,1]],values:[0,16,32]},
 {sb:0,sc:0,sd:1,ef:[[0,0],[1,0],[0,1],[1,1]],values:[8,24,40,56]},
 {sb:0,sc:1,sd:0,ef:[[0,0],[1,0],[0,1],[1,1]],values:[4,20,36,52]},
 {sb:0,sc:1,sd:1,ef:[[0,0],[0,1]],values:[12,44]},
 {sb:1,sc:0,sd:0,ef:[[0,0],[1,0],[0,1],[1,1]],values:[2,18,34,50]}
 ];
 for(const [i,b] of cases.entries()){
  ck("fixed logical branch arithmetic "+i,eq(b.ef.map(([e,f])=>2*b.sb+4*b.sc+8*b.sd+16*e+32*f),b.values));
  ck("retained branch set "+i,eq(x.logical_branches[i].values,b.values));
 }
 ck("fixed branch union equals17",eq(cases.flatMap(b=>b.values).sort((a,b)=>a-b),expectedValues));
 ck("no source graph or occurrence claim",x.graph_algorithms===false&&x.native_execution===false&&s.includes("No converse, actual occurrence, predecessor completion, or temporal closure"));
 ck("source status uncompiled",s.includes("SOURCE_ONLY_UNCOMPILED")&&x.native===null&&x.runtime===null&&x.base_commit===null);
 return {schema:"p196-seventeen-mask-cover-independent-checks-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,source:x.source.identity,audit:x.audit.identity,full_arguments:15,project_nodes:2,project_edges:1,graph_algorithms:false,native_execution:false,qualification:"Independent complete source/full-type reading and fixed logical-branch arithmetic. No mask-graph rerun, sufficiency, actual occurrence or native claim."};
}
