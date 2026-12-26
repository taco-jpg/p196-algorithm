
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewActualTenFollowing(input) {
 const checks=[],read=x=>typeof x==="string"?x:x.content;
 const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const exact=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
 const expected={
 current:[3148069,"5e5334df76ced9c4bd3383905fbf29550c9c8ba3e866f931e8474b48ef165199","3c8ead9d67d95591a3985f589bd5daaa6af1d1d2"],
 parent:[2932349,"098e26a5fe9f3b42c6f1c1b6e785c8bdee7401bfa45420d3e57f35cb113b6ace","f14779c2bb348e0f19f31972be3e5609eec4123d"],
 physical:[120503,"75951d18e945dadc31e82c52f13d65b56b14d12e1f4bee188444013b4b9f10b1","c73090aa58c993dc09b22ca2ab0e5f4c54ea2af9"],
 parentReview:[35363,"7d1a0f6676ec9e23d236d32f3c434cbcb0028868b01c2248a9d3f5ebc54504b3","66661e087c676a0ed8f1c3268a7e2a1dad3692e7"],
 physicalReview:[15064,"61d13272fd2e3e3e029f54585f9436c6326e23ddd08e830364b0a4cc7fdd3996","00b5fd70030a0c93a122dc8dccab936afa36ecef"]};
 for(const[k,e]of Object.entries(expected)){const p=pin(input[k]);check("immutable input "+k,p.bytes===e[0]&&p.sha256===e[1]&&p.git_blob===e[2]);}
 const packet=JSON.parse(input.current),parent=JSON.parse(input.parent),physical=JSON.parse(input.physical);
 const f=n=>read(packet.files[n]),pf=n=>read(parent.files[n]),gf=n=>read(physical.files[n]);
 const c=JSON.parse(f("CONSTRUCTION.json")),m=JSON.parse(f("ENDPOINTS.json"));
 const pc=JSON.parse(pf("CONSTRUCTION.json")),pm=JSON.parse(pf("ENDPOINTS.json")),gm=JSON.parse(gf("ENDPOINTS.json"));
 const s=f(m.source.path),a=f("ImportedAudit.lean.txt"),ps=pf(pm.source.path),gs=gf(gm.source.path);
 const projection=JSON.parse(f("context/ParentThirteenFollowing.CONSTRUCTION_PROJECTION.json")),repair=JSON.parse(f("context/ParentThirteenFollowing.REPAIR.json"));
 const pr=JSON.parse(input.parentReview),gr=JSON.parse(input.physicalReview),prov=JSON.parse(f("PROVENANCE.json"));
 check("twenty complete payload files",Object.keys(packet.files).length===20);
 for(const[n,v]of Object.entries(packet.files))check("complete payload identity "+n,exact(pin(read(v)),v));
 for(const[k,v]of Object.entries(projection))check("exact parent construction "+k,same(v,pc[k]));
 for(const[n,t]of [["context/ParentThirteenFollowing.lean.txt",ps],["context/ParentThirteenFollowing.ENDPOINTS.json",pf("ENDPOINTS.json")],["context/ParentThirteenFollowing.REPAIR.json",pf("REPAIR.json")],["context/ElevenFiveFourMirroredTenFollowing.lean.txt",gs],["context/TenFollowing.ENDPOINTS.json",gf("ENDPOINTS.json")]])check("exact dependency context "+n,f(n)===t);
 check("prior independent reviews bind current dependencies",exact(pr.source,pin(ps))&&exact(gr.source,pin(gs))&&pr.check_count===166&&gr.check_count===73);
 check("embedded s generic review is distinguished",pin(f("context/ThirteenFollowing.independent_review.json")).git_blob==="e7925ee4270d17d672ba893732bfbd1f7c6e6d32");
 check("historical pending metadata and rejected parent preserved",prov.parent.independent_review==="PENDING"&&prov.generic.independent_review==="PENDING"&&prov.parent.original_packet==="411d3453e50b1f2283251eb6cddba075b92bf831");


 function header(text,marker){
  const start=text.indexOf(marker);if(start<0)throw Error("Missing header");
  const stack=[],pair={")":"(","]":"[","}":"{"};
  for(let i=start+marker.length;i<text.length;i++){
   if(!stack.length&&text.startsWith(" := by\n",i))return {full:text.slice(start,i),body:text.slice(start+marker.length,i)};
   const x=text[i];if("([{".includes(x))stack.push(x);else if(")]}".includes(x)&&stack.pop()!==pair[x])throw Error("Unbalanced full type");
  }throw Error("Missing top-level proof");
 }
 const ph=header(ps,"theorem "+pc.name+"\n"+pc.original_public_arguments+" :\n");
 const pe=header(pm.type_examples[0],"example\n"+pc.original_public_arguments+" :\n");
 check("whole literal parent survives top-level proof scan",c.retained_parent_goal===ph.body);
 check("whole expanded parent survives top-level proof scan",c.retained_expanded_parent_goal===pe.body);
 check("original public parameters byte-exact",c.original_public_arguments===pc.original_public_arguments);
 check("no new public room or selected premise",!/\b(?:selected|hRoom|hCover|hUSTen|hQSNine)\b/.test(c.original_public_arguments));
 check("corrected selected certificate is exact",c.selected_fields_alpha===pc.selected_fields_alpha&&repair.new_antecedent==="∀ selected, ("+pc.selected_fields_alpha+")");
 check("all prior point clauses retained",c.new_piece===pc.new_piece.slice(0,-1)+" ∧\n"+c.new_consequence+")");
 check("all expanded prior point clauses retained",c.expanded_new_piece===pc.expanded_new_piece.slice(0,-1)+" ∧\n"+c.expanded_new_consequence+")");
 check("outer same-witness result retained",c.added_conclusion===pc.added_conclusion.slice(0,-pc.new_piece.length)+c.new_piece);
 check("expanded outer same-witness result retained",c.expanded_added_conclusion===pc.expanded_added_conclusion.slice(0,-pc.expanded_new_piece.length)+c.expanded_new_piece);
 check("new antecedent does not confuse selected with time t",c.new_consequence.includes("∀ selected, ("+c.selected_fields_alpha+")")&&!/\bt\b/.test(c.new_consequence));
 check("literal new full type has no hidden predicate",c.new_consequence===c.expanded_new_consequence);
 const head="theorem "+c.name+"\n"+c.original_public_arguments+" :\n    ("+c.retained_parent_goal+") ∧\n"+c.added_conclusion;
 const built="import "+c.parent_module+"\nimport "+c.core_module+"\n\n"+c.module_comment+"namespace "+c.module+"\n"+c.opens+c.copied_helpers+head+" := by\n"+c.public_proof+"\n#print axioms "+c.module+"."+c.name+"\n\nend "+c.module+"\n";
 check("entire source reconstruction",built===s);
 check("balanced complete public type",header(s,"theorem "+c.name+"\n").full===head);
 check("source and audit descriptor authority",exact(pin(s),m.source)&&exact(pin(s),c.source)&&exact(pin(a),m.audit)&&exact(pin(a),c.audit));
 check("exact imports and public endpoint count",same(s.match(/^import .+$/gm),["import "+c.parent_module,"import "+c.core_module])&&same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[c.name]));
 check("source guard and options",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|by_contra|elab|macro)\b|#eval|set_option linter\./.test(s)&&c.opens.includes("set_option maxHeartbeats 4000000"));
 const example="example\n"+c.original_public_arguments+" :\n    ("+c.retained_expanded_parent_goal+") ∧\n"+c.expanded_added_conclusion+" := by\n  exact "+c.module+"."+c.name+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 const auditHeader="import "+c.module+"\n"+c.opens,prints="#print axioms "+c.module+"."+c.name+"\n";
 check("entire imported full1 type",m.type_examples.length===1&&m.type_examples[0]===example);
 check("literal audit renderer",a===auditHeader+example+"\n"+prints);
 check("canonical audit renderer",a===auditHeader+example.trimEnd()+"\n\n"+prints);
 check("balanced expanded type",header(example,"example\n").full===example.slice(0,example.lastIndexOf(" := by\n")));
 const gh=header(gs,"theorem physical_low_one_zero_zero_back_one_one_zero\n").full;
 const gi=gh.indexOf(" :\n    let T :=");check("physical header boundary",gi>0);
 const physicalResult=gh.slice(gi+3).replace(/\bi\b/g,"w");
 check("entire four-row physical type retained",c.new_consequence.includes(physicalResult));
 check("new U10/Q9 only conclusion-side",c.new_consequence.includes("u s=10 → Q s=9 →")&&!c.original_public_arguments.includes("u s"));


 const copied=pc.copied_helpers.slice(pc.copied_helpers.indexOf("private theorem same_exit_after_entry_nine"))+pc.new_helpers.slice(pc.new_helpers.indexOf("private theorem same_selected_cover"));
 check("three exact copied order helpers",c.copied_helpers===copied&&(copied.match(/^private theorem /gm)||[]).length===3);
 const prefix=pc.public_proof.slice(0,pc.public_proof.indexOf("  intro hFive\n"))
  .replace(pc.parent_module.split(".").at(-1)+"."+pc.parent_name,pc.module.split(".").at(-1)+"."+pc.name)
  .replace("hNoTwelve,hFourteen,hThirteenAdvance⟩","hNoTwelve,hFourteen,hThirteenAdvance,hSFollowing⟩")
  .replace("hNoTwelve,hFourteen,hThirteenAdvance,?_⟩","hNoTwelve,hFourteen,hThirteenAdvance,hSFollowing,?_⟩");
 check("same x/r/n reconstruction with every old field",c.public_proof.startsWith(prefix));
 const spans=[
 ["whole parent first","refine ⟨hparent,?_⟩"],
 ["typed U clock","change carry u L=0 at hcU"],
 ["typed T clock","change carry T L=0 at hcT"],
 ["typed R clock","change carry R L=0 at hcR"],
 ["same selected s profile","hSFollowing hFive hQFour hQNine selected\n    hSelectedExit hBeforeSelected hUPThirteen"],
 ["old q equality boundary","· exact Or.inl hAtQ"],
 ["strict s derived","same_exit_after_entry_nine Q s selected hQSNine hSLe hExitAt"],
 ["next weak bound","have hWLe : w≤selected := Nat.succ_le_of_lt hSBefore"],
 ["interior w derived","have hWL : w<L := Nat.lt_of_le_of_lt hWLe hSelectedL"],
 ["same prefix supplies cover","same_selected_cover Q k w selected\n      hKW hWLe hSelectedPrefix hExitAt"],
 ["old profile projection order","obtain ⟨_hLower,_hUpper,hRows,_hIncoming⟩"],
 ["actual cuts projected","exact ⟨hUL,hUB,hTL,hTB,hRL,hRB⟩"],
 ["U9 row excluded","(by decide : (10 : Nat)≠9) (hUSTen.symm.trans hU)"],
 ["Q10 row excluded","(by decide : (9 : Nat)≠10) (hQSNine.symm.trans hQ)"],
 ["same canonical row","NormalizationBridge.canonical_admissible (orbit 196 t) d L hd"],
 ["exact physical arguments","u L w hu hWL hcU hcT hcR hULW hUBW hTLW hTBW hRLW hRBW hQCover"],
 ["full profile and position retained","exact ⟨hSBefore,hWLe,hProfile,hOrdering⟩"]
 ];
 for(const[name,span]of spans)check(name,c.public_proof.includes(span));
 check("both U11 input rows excluded separately",(c.public_proof.match(/\(by decide : \(10 : Nat\)≠11\) \(hUSTen\.symm\.trans hU\)/g)||[]).length===2);
 check("one physical call and three same-selected equality arguments",(c.public_proof.match(/ElevenFiveFourMirroredTenFollowing\.physical_low_one_zero_zero_back_one_one_zero/g)||[]).length===1&&(c.public_proof.match(/same_selected_non_nine Q k w selected/g)||[]).length===3);
 check("main proof introduces no arithmetic search or witness choice",!/\b(?:omega|interval_cases|choose|Classical\.choose|native_decide)\b/.test(c.public_proof));
 const rows=[[15,12,4,9,1,0,1],[15,12,5,10,1,1,0],[15,12,5,11,1,1,1],[16,13,7,14,0,1,0]];
 for(const[index,[u,t,r,q,ub,tb,rb]]of rows.entries()){
  const literal="(u w="+u+" ∧ T w="+t+" ∧ R w="+r+" ∧ Q w="+q+" ∧ carry u (L-(w+1))="+ub+" ∧ carry T (L-(w+1))="+tb+" ∧ carry R (L-(w+1))="+rb+" ∧ carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=0)";
  check("complete ten-field row "+index,c.new_consequence.includes(literal));
  const ordered="("+(index===0?"w<selected":"w=selected")+" ∧ u w="+u+" ∧ T w="+t+" ∧ R w="+r+" ∧ Q w="+q+")";
  check("exact correlated selected position "+index,c.new_consequence.includes(ordered)&&c.public_proof.includes(ordered));
 }
 const rawVerifier=f("verify_source.mjs"),vStart=rawVerifier.indexOf("function verify(d, hash) {"),vEnd=rawVerifier.indexOf("\nconst metadata=json",vStart);
 check("inspected data-only verifier boundary",vStart>=0&&vEnd>vStart);
 const verifier=new Function("return ("+rawVerifier.slice(vStart,vEnd)+");")();
 const author=verifier({construction:c,parentConstruction:projection,parentSource:ps,parentMetadata:pm,parentRepair:repair,genericMetadata:gm,genericSource:gs,genericHead:f("context/TenFollowing.PUBLIC.lean.txt"),metadata:m,source:s,audit:a},pin);
 check("author64 data-only checks independently reproduced",same(author,JSON.parse(f("AUTHOR_CHECKS.json")))&&author.check_count===64);
 check("zero native and assignment-search declarations preserved",packet.native_runs===0&&packet.assignment_searches===0&&prov.native_runs===0&&prov.assignment_searches===0);


 const math=[
 "The entire corrected f147 parent is the first conjunct in source and expanded audit. The original canonical row, prefix, six clocks and palindrome premise remain unchanged.",
 "The added result keeps the supplied f/a/e histories and exact x,r,n already selected by the parent; every old field is returned with the same witnesses.",
 "The corrected selected certificate is literal. The new antecedent contains no free original time t in selected-exit indices; rejected411d is preserved only as history.",
 "The coordinate chain is i=x+2+n, j=i+2, m=i+3, k=i+4, p=i+5, q=i+6, v=i+7, s=i+8 and w=i+9. Original offset r is not shadowed.",
 "The q=selected boundary exit is returned unchanged. In the continuing arm q<selected, v<selected and s<=selected come from the retained s-column theorem.",
 "Only conclusion-side U_s10 and Q_s9 trigger the added point theorem. The entire parent continues to retain the U_s9 arm and all other s exits.",
 "Q_s9 differs from the selected exit cover10/11/14, so s<=selected implies s<selected. This yields w<=selected and w<L without a new public room assumption.",
 "Five successor inequalities give k<=w. The same prefix supplies Q_w9 before selected; the selected endpoint supplies10/11/14 at equality.",
 "The old s profile is projected in lower/upper/rows/incoming order. U_s10 and Q_s9 select only the existing(10,1,4,9) row, using explicit numeral inequalities for the other four arms.",
 "That row gives the actual w lows100 and backwards110. All six cuts are projected and passed in the physical API's required order.",
 "Current-row admissibility is obtained from the original Canonical(orbit196 t) hypothesis. Local U/T/R aliases are explicitly normalized before the physical call.",
 "The new physical endpoint is called once with the same u/L/w, actual six cuts, derived interior room and same-exit Q cover. No scalar proof is repeated.",
 "All four ten-field rows survive: (15,12,4,9;1,0,1), (15,12,5,10;1,1,0), (15,12,5,11;1,1,1), (16,13,7,14;0,1,0), each retaining next low110.",
 "The Q9 row is strictly before the same selected exit. Every Q10/11/14 row equals selected, because an earlier retained prefix position would have Q9.",
 "The complete physical row disjunction remains alongside its ordering refinement; reflected carries and next lows are not reduced to coefficient-only bounds.",
 "All preceding A/E alternatives remain in the literal parent and repeated selected profile. The new theorem adds no incoming A/E or recurrence assertion at w.",
 "Three private order helpers are copied exactly from the corrected parent. The actual proof uses no broad omega call, assignment enumeration or new witness selection.",
 "The complete full1 imported type is reconstructed from the exact expanded parent and literal new four-row result. Both audit renderers and the balanced top-level proof boundaries match.",
 "Historical packet metadata marked dependency reviews pending. The later exact parent166+19 and physical73+13 reviews are bound externally here; no native acceptance is inferred."
 ];
 return {
  schema:"p196-support-actual-ten-following-independent-source-review-v2",
  status:"PASS_SOURCE_API_FULL1_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root/direct196_frontier",
  packet:pin(input.current),module:c.module,endpoints:m.endpoints,source:pin(s),audit:pin(a),
  parent:{packet:pin(input.parent),source:pin(ps),audit:pr.audit,independent_review:pin(input.parentReview),prior_check_count:pr.check_count},
  physical:{packet:pin(input.physical),source:pin(gs),audit:gr.audit,independent_review:pin(input.physicalReview),prior_check_count:gr.check_count},
  original_public_arguments:c.original_public_arguments,full_public_type:pin(head),full_imported_type:pin(example),preserved_parent_type:pin(c.retained_parent_goal),preserved_expanded_parent_type:pin(c.retained_expanded_parent_goal),new_consequence:c.new_consequence,
  check_count:checks.length,checks,mathematical_finding_count:math.length,mathematical_findings:math.map((finding,i)=>({id:"M"+String(i+1).padStart(2,"0"),finding})),
  author_check_count_reproduced:author.check_count,source_changed:false,changes_requested:[],
  execution:{pure_javascript_review:1,inspected_author_javascript:1,host:0,lean:0,checker:0,old_native:0,provider_acquisitions:0,ref_mutations:0,assignment_searches:0},
  recovery:{runtime_replaced_during_unfrozen_prior_review:true,prior_verdict_frozen:false,exact_inputs_recovered_from_immutable_blobs:true,completed_prior_reports_preserved:true,source_or_native_side_effects:0},
  limitations:["This is source/API/full-type review, not Lean elaboration, replay, native audit, performance evidence or canonical acceptance.","Prior source reviews are reused by exact byte identity without old proof execution.","The complete imported type remains in the exact588305-byte audit, with its construction and identity verified here."]
 };
}
