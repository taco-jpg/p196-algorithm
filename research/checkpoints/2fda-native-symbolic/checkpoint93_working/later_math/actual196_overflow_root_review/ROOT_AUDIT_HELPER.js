function(){
 const h=eval("("+load("rootTextPinsFastHelper")+")"),checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const src={image:load("actual196OverflowImageBody"),earlier121:load("actual196OverflowEarlier121Body"),blocks:load("actual196OverflowBlocksBody")},keys={image:"actual196OverflowImage",earlier121:"actual196OverflowEarlier121",blocks:"actual196OverflowBlocks"};
 const prints={image:["zeroEleven_preimage_iff","spatial_recurrence","zeroEleven_digit_decoder","centre_restriction","zeroEleven_nextColumns_injective","actual196_overflow_palindrome_source"],earlier121:["zeroEleven_value_identity","zeroEleven_even_image_dvd121","actual196_two_step_overflow_divisibility"],blocks:["blocks_iff_closed_walk","zeroEleven_source_blocks","actual196_overflow_source_blocks"]};
 for(const [k,b]of Object.entries(src)){
  ck(k+":exact-source-pins",eq(h(b),load(keys[k]+"Pins")));
  ck(k+":exact-direct-import",eq(b.split("\n").filter(x=>x.startsWith("import ")),[k==="image"?"import P196.Foundations.LychrelDigitSums":"import P196.Actual196OverflowImage"]));
  ck(k+":all-and-only-public-axiom-print-requests",eq(b.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),prints[k]));
  ck(k+":no-proof-holes-custom-axioms-or-native-evaluation",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(b.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  ck(k+":explicit-finite-tactic-budget",b.includes("set_option autoImplicit false")&&b.includes("set_option maxRecDepth 10000")&&b.includes("set_option maxHeartbeats 800000"));
  ck(k+":actual-time-and-canonical-inlet-retained",b.includes("Canonical (Lychrel196.orbit 196 k) d L")&&b.includes("Lychrel196.orbit 196 (k + 2)")&&b.includes("NormalizationBridge.canonical_admissible"));
  ck(k+":no-free-cap-or-temporal-return-hypothesis",!/\b(?:ReturningRightCaps|FreeExterior|N228|neutralNineReturn|periodicExterior)\b/.test(b.replace(/\/-[\s\S]*?-\//g,"")));
 }
 const fbody=load("actual196FoundationBody");
 ck("foundation:exact-reviewed-source",eq(h(fbody),load("actual196FoundationPins")));
 ck("foundation:Std-only-project-closure",eq(fbody.split("\n").filter(x=>x.startsWith("import ")),["import Std"]));
 const api1=load("actual196OverflowImageFoundationAPI"),api2=load("actual196Earlier121FoundationAPI");
 for(const [set,api]of [["image",api1],["earlier121",api2]])for(const [name,rows]of Object.entries(api)){
  ck(set+":exact-invoked-foundation-declaration:"+name,rows.length>0&&rows.every(row=>fbody.includes(row.body)));
 }
 const rows=[];let scalarInputs=0;
 for(let a=0;a<=18;a++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){
  scalarInputs++;const x=(a+u)%10,y=(a+v)%10,d=Math.floor((a+u)/10),e=Math.floor((a+v)/10),w=x+y;
  if(w!==0&&w!==11)continue;
  rows.push({a,u,v,d,e,x,y,w});
  ck("local-row:"+[a,u,v].join(","),d===e&&(w===0?u===v&&u<=e&&a+u===10*e&&x===0:u+v===1&&a===5+10*e&&x===5+u));
 }
 const compact=rows.map(r=>[r.a,r.u,r.v,r.d,r.e,r.w]).sort((a,b)=>a.join(",").localeCompare(b.join(",")));
 const expected=[[0,0,0,0,0,0],[9,1,1,1,1,0],[10,0,0,1,1,0],[5,0,1,0,0,11],[5,1,0,0,0,11],[15,0,1,1,1,11],[15,1,0,1,1,11]].sort((a,b)=>a.join(",").localeCompare(b.join(",")));
 ck("all76-local-inputs-give-exact-seven-rows",scalarInputs===76&&eq(compact,expected));
 const phase=(u,d)=>u===0?(d===0?"quiet":"rise"):(d===0?"fall":"hold"),edges=[];let edgeAssignments=0;
 for(let a=0;a<=18;a++)for(let u=0;u<=1;u++)for(let d=0;d<=1;d++)for(let e=0;e<=1;e++){
  edgeAssignments++;
  if((a+u===10*d&&u<=d&&e===u)||(a===5+10*d&&u+e===1))edges.push([phase(u,d),a,phase(d,e)]);
 }
 const expectedEdges=[["quiet",0,"quiet"],["quiet",5,"rise"],["rise",10,"fall"],["rise",15,"hold"],["hold",9,"hold"],["hold",15,"fall"],["fall",5,"quiet"]];
 ck("all152-local-edge-inputs-give-exact-seven-edges",edgeAssignments===152&&eq(edges.map(JSON.stringify).sort(),expectedEdges.map(JSON.stringify).sort()));
 ck("blocks:last-physical-edge-explicit",src.blocks.includes("have hilast : i = L - 1")&&src.blocks.includes("have hqi : q i = 5")&&src.blocks.includes("have hu : carry q i = 1")&&src.blocks.includes("have hd : carry q (i + 1) = 0")&&src.blocks.includes("exact Edge.fall_five"));
 ck("blocks:no-coefficient-outside-physical-width-used-at-final-edge",src.blocks.includes("by_cases hn : i + 1 < L")&&src.blocks.includes("if_neg hn")&&!src.blocks.slice(src.blocks.indexOf("  · have hilast : i = L - 1")).split("private theorem physical_walk")[0].includes("carry q (L + 1)")&&!src.blocks.slice(src.blocks.indexOf("  · have hilast : i = L - 1")).split("private theorem physical_walk")[0].includes("q (L + 1)"));
 ck("earlier121:exact-whole-word-identity",src.earlier121.includes("2 * value q L = 11 * maskValue q L + 99 * innerCarryValue q L"));
 ck("earlier121:carry-values-preserve-two-zero-boundaries",src.earlier121.includes("100 * value (fun i => carry q (i + 2)) M")&&src.earlier121.includes("10 * value (fun i => carry q (i + 2)) M")&&src.earlier121.includes("have hRlast")&&src.earlier121.includes("have hRtop"));
 ck("earlier121:even-symmetry-and-gcd-two-argument-retained",src.earlier121.includes("AstraModular.even_symmetric_value_dvd11")&&src.earlier121.includes("have heven : (s + 9 * e) % 2 = 0")&&src.earlier121.includes("refine ⟨(s + 9 * e) / 2, ?_⟩"));
 ck("earlier121:existing-later-121-theorem-reused",src.earlier121.includes("AstraModular.even_width_palindromic_overflow_dvd121"));
 ck("image:generic-numeric-inverse-reused",src.image.includes("ReverseAddInverse.symmetric_value_injective"));
 ck("image:odd-centre-evenness-retained",src.image.includes("ha.2.2.2.2 i hi hmid")&&src.image.includes("(q i = 0 ∨ q i = 10) ∧ output q i = 0"));
 const out={schema:"P196_ROOT_ACTUAL196_OVERFLOW_THREE_SOURCE_AUDIT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_REVIEW_STRICT_PENDING":"FAIL",reviewer:"/root",checks,check_count:checks.length,sources:Object.fromEntries(Object.entries(keys).map(([k,v])=>[k,load(v+"Pins")])),foundation:load("actual196FoundationPins"),public_endpoint_print_requests:prints,scalar_inputs:scalarInputs,seven_rows:rows,edge_assignments:edgeAssignments,seven_edges:edges,scalar_checks_replace_Lean:false,proof_invocations:0,strict_compile:"NOT_INVOKED",official_kernel_replay:"NOT_INVOKED",separate_imported_axiom_audit:"NOT_INVOKED",accepted:false,actual196_resolved:false};
 store("actual196OverflowThreeRootAudit",out);if(!checks.every(x=>x.pass))throw Error(JSON.stringify(checks.filter(x=>!x.pass)));return {checks:checks.length,scalarInputs,rows:rows.length,edgeAssignments,edges:edges.length,status:out.status};
}
