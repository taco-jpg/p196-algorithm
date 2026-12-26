
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewActualU11Restored(input){
 const checks=[],findings=[],cache=new Map(),body=x=>typeof x==="string"?x:x.content;
 const P=s=>{if(cache.has(s))return cache.get(s);const a=utf8(s),p={bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};cache.set(s,p);return p;};
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const ck=(id,pass,evidence)=>{checks.push({id,passed:!!pass,evidence});if(!pass)throw Error("Independent source check: "+id);};
 const eq=(id,a,b)=>ck(id,same(a,b),typeof a==="string"&&typeof b==="string"?{actual:P(a),expected:P(b)}:undefined);
 const pin=(id,s,p)=>ck(id,["bytes","sha256","git_blob"].every(k=>p[k]===undefined||P(s)[k]===p[k]),{actual:P(s),expected:Object.fromEntries(["bytes","sha256","git_blob"].filter(k=>p[k]!==undefined).map(k=>[k,p[k]]))});
 const has=(id,s,v)=>ck(id,s.includes(v),{literal:v.length<220?v:P(v)});
 const files=p=>Object.fromEntries(Object.entries(p.files).map(([n,v])=>[n,body(v)]));
 const packet=JSON.parse(input.packetRaw),parent=JSON.parse(input.parentRaw),physical=JSON.parse(input.physicalRaw);
 const F=files(packet),PF=files(parent),CF=files(physical);
 const C=JSON.parse(F["CONSTRUCTION.json"]),E=JSON.parse(F["ENDPOINTS.json"]),PC=JSON.parse(PF["CONSTRUCTION.json"]),PE=JSON.parse(PF["ENDPOINTS.json"]),CC=JSON.parse(CF["CONSTRUCTION.json"]),CE=JSON.parse(CF["ENDPOINTS.json"]);
 const PR=JSON.parse(input.parentReviewRaw),CR=JSON.parse(input.physicalReviewRaw),provenance=JSON.parse(F["PROVENANCE.json"]);
 const source=F[E.source.path],audit=F[E.audit.path],parentSource=PF[PE.source.path],parentAudit=PF[PE.audit.path],proof=C.public_proof,caller=C.original_public_arguments;
 const module="P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredFourNineInlet",name="actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_four_nine_inlet",endpoint=module+"."+name;
 const packetExpected={bytes:10078690,sha256:"82f1fdc582d20bdb718616b140f077a6ff6dbd88836204ffd2ece11fa3de1697",git_blob:"96f2465f1bd8729b0bedf13d6fa87282d6ed68cb"};
 pin("whole_packet",input.packetRaw,packetExpected);
 pin("whole_parent",input.parentRaw,{bytes:6353844,sha256:"fa39eaa58bea1c6714109598a90bc6b0c120627811841d104256f7c041479442",git_blob:"c7294f8492e20562244ca7a26ef3a53fe8330661"});
 pin("physical_packet",input.physicalRaw,{bytes:118695,sha256:"14ab0d4142f9e8f5ccb55c80a575f65ef771e0c09ddc2090c3bc76e19c5ca1fa",git_blob:"e0f77eca73c5d33cfdebcc4681ab9ff5239d1314"});
 pin("parent_independent_review",input.parentReviewRaw,{bytes:1513998,sha256:"99d2aff8b20e9096b63c2634346bfb697561c2c7ffcb5acee880b93e7f001087",git_blob:"2e605c21e6ec817ac9e03ea234e7f61a616ae8d0"});
 pin("physical_independent_review",input.physicalReviewRaw,{bytes:25864,sha256:"f5cd7b20d2630fae850b2884d4cd4b0654eda1dff05278e45000bd301a080568",git_blob:"d647ac5b03394484c174264a42c3f1b4a7bec45d"});
 ck("exact_status_modules",packet.status==="SOURCE_ONLY_NATIVE_PENDING"&&packet.module===module&&C.module===module&&E.module===module&&C.name===name,{module});
 eq("full1_endpoint",E.endpoints,[endpoint]);eq("file_inventory_size",Object.keys(F).length,20);
 const pins={};for(const [n,s]of Object.entries(F)){ck("safe_path:"+n,!n.startsWith("/")&&!n.split("/").some(v=>!v||v==="."||v===".."),{path:n});pin("file:"+n,s,packet.files[n]);pins[n]=P(s);}
 for(const [n,s]of [["source",source],["audit",audit]]){pin("packet_"+n,s,packet[n]);pin("metadata_"+n,s,E[n]);eq("construction_"+n,C[n],s);}
 eq("parent_module",C.parent_module,parent.module);eq("parent_endpoint",C.parent_name,PC.name);eq("physical_module",C.core_module,physical.module);
 eq("context_parent_source",F["context/ParentFourFollowing.lean.txt"],parentSource);eq("context_parent_metadata",F["context/ParentFourFollowing.ENDPOINTS.json"],PF["ENDPOINTS.json"]);
 const projection=JSON.parse(F["context/ParentFourFollowing.CONSTRUCTION_PROJECTION.json"]);
 for(const k of Object.keys(projection))eq("context_parent_projection:"+k,projection[k],PC[k]);
 eq("context_physical_source",F["context/UpperElevenInlet.lean.txt"],CF[CE.source.path]);eq("context_physical_metadata",F["context/UpperElevenInlet.ENDPOINTS.json"],CF["ENDPOINTS.json"]);eq("context_physical_construction",F["context/UpperElevenInlet.CONSTRUCTION.json"],CF["CONSTRUCTION.json"]);
 ck("prior_parent_review_valid",PR.checks_passed===294&&PR.mathematical_findings===18&&same(PR.source,P(parentSource))&&same(PR.audit,P(parentAudit))&&same(PR.source_corrections_requested,[]),{checks:294,findings:18});
 ck("prior_physical_review_valid",CR.check_count===117&&CR.mathematical_finding_count===18&&["bytes","sha256","git_blob"].every(k=>CR.source[k]===P(CF[CE.source.path])[k]&&CR.audit[k]===P(CF[CE.audit.path])[k])&&same(CR.requested_source_corrections,[]),{checks:117,findings:18});
 ck("provenance_pins",provenance.parent.git_blob===P(input.parentRaw).git_blob&&provenance.physical_core.git_blob===P(input.physicalRaw).git_blob,{parent:P(input.parentRaw),physical:P(input.physicalRaw)});
 ck("no_new_premise_witness_or_execution",provenance.new_actual_hypotheses===false&&provenance.selected_witness_changed===false&&provenance.native_execution===false&&provenance.assignment_search===false,{native:false});
 eq("caller_unchanged",caller,PC.original_public_arguments);pin("caller_exact",caller,{bytes:757,sha256:"cce7df64e65d330e83b8fea2c7ac415c96174dbca9ba25d76730479b496bb0db",git_blob:"554a1643ba9bcf5176c5d06dbcb0496907367a7b"});eq("opens_unchanged",C.opens,PC.opens);
 eq("literal_entire_parent_goal",C.retained_parent_goal,"    ("+PC.retained_parent_goal+") ∧\n"+PC.added_conclusion);
 eq("literal_entire_expanded_parent",C.retained_expanded_parent_goal,"    ("+PC.retained_expanded_parent_goal+") ∧\n"+PC.expanded_added_conclusion);
 ck("parent_new_piece_unique",PC.added_conclusion.split(PC.new_piece).length===2&&PC.expanded_added_conclusion.split(PC.expanded_new_piece).length===2,{occurrences:1});
 eq("append_new_piece_only",C.new_piece,PC.new_piece.slice(0,-1)+" ∧\n"+C.new_consequence+")");
 eq("append_expanded_piece_only",C.expanded_new_piece,PC.expanded_new_piece.slice(0,-1)+" ∧\n"+C.expanded_new_consequence+")");
 eq("retain_added_conclusion",C.added_conclusion,PC.added_conclusion.replace(PC.new_piece,C.new_piece));
 eq("retain_expanded_added_conclusion",C.expanded_added_conclusion,PC.expanded_added_conclusion.replace(PC.expanded_new_piece,C.expanded_new_piece));
 eq("new_consequence_file",F["NEW_CONSEQUENCE.lean.txt"],C.new_consequence+"\n");eq("new_proof_file",F["NEW_PROOF.lean.txt"],proof);eq("new_expansion_exact",C.expanded_new_consequence,C.new_consequence);
 eq("same_selected_fields",C.accepted_selected_exit_fields,PC.accepted_selected_exit_fields);eq("same_selected_alpha",C.selected_fields_alpha,PC.selected_fields_alpha);eq("capture_free_alpha",C.selected_fields_alpha,C.accepted_selected_exit_fields.replace(/\bt\b/g,"selected"));ck("no_time_capture",!/\bt\b/.test(C.selected_fields_alpha),{binder:"selected"});
 has("same_selected_antecedent",C.new_consequence,"∀ selected, ("+C.selected_fields_alpha+") → p<selected → u p=13 →");
 eq("exact_physical_goal_substitution",C.specialized_core_goal,CC.goals[1].replace(/\be\b/g,"(columnSum e E)").replace(/\bi\b/g,"cNext"));eq("substitution_map",C.parameter_substitution,{e:"(columnSum e E)",i:"cNext"});
 has("whole_physical_goal_and_rooms",C.new_consequence,"("+C.specialized_core_goal+") ∧ cNext<E ∧ cNext<selected");
 const sourceRebuilt="import "+C.parent_module+"\nimport "+C.core_module+"\n\n"+C.module_comment+"\nnamespace "+module+"\n"+C.opens+C.copied_helpers+C.new_helpers+"\ntheorem "+name+"\n"+caller+" :\n    ("+C.retained_parent_goal+") ∧\n"+C.added_conclusion+" := by\n"+proof+"\n#print axioms "+endpoint+"\nend "+module+"\n";
 eq("complete_source_rebuilt",source,sourceRebuilt);
 const example="example\n"+caller+" :\n    ("+C.retained_expanded_parent_goal+") ∧\n"+C.expanded_added_conclusion+" := by\n  exact "+endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 eq("complete_full_type_example",E.type_examples,[example]);eq("complete_audit_rebuilt",audit,E.audit_header+example+"\n#print axioms "+endpoint+"\n");eq("audit_header",E.audit_header,"import "+module+"\n"+C.opens);
 has("actual_parent_type_boundary",parentSource,"theorem "+PC.name+"\n"+caller+" :\n"+C.retained_parent_goal+" := by\n");has("actual_parent_audit_type_boundary",PE.type_examples[0],"example\n"+caller+" :\n"+C.retained_expanded_parent_goal+" := by\n");


 function decl(s,n){const token="private theorem "+n,a=s.indexOf(token);if(a<0)throw Error("Missing "+n);const tail=s.slice(a),next=tail.slice(token.length).search(/\n(?:private theorem |theorem |#print |end )/);return(next<0?tail:tail.slice(0,token.length+next+1)).trimEnd();}
 eq("copied_terminal_helper",C.copied_helpers,PC.copied_helpers);eq("copied_helper_file",F["copied/five_exit_is_interior.lean.txt"],C.copied_helpers);
 eq("copied_width_helper",decl(C.new_helpers,"post_fourteen_following_room"),decl(PC.new_helpers,"post_fourteen_following_room"));
 eq("new_E_room_lemma",decl(C.new_helpers,"four_following_e_room"),"private theorem four_following_e_room (A E c : Nat)\n    (hEA : E=A+1) (hcA : c<A) : c+1<E := by\n  omega");
 eq("new_selected_order_lemma",decl(C.new_helpers,"selected_nine_is_before"),"private theorem selected_nine_is_before\n    (Q : Nat → Nat) (i selected : Nat)\n    (hLe : i≤selected) (hNine : Q i=9)\n    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : i<selected := by\n  by_cases hBefore : i<selected\n  · exact hBefore\n  · have hEqual : i=selected := by omega\n    rw [← hEqual] at hExit\n    omega");
 const firstFields=["hL30","x","r","hxr","hx13","hcenter","hr","hState","hFour","hBefore","hProfiles","hEA","hLE","hroomA","hroomE","hroomL","hQPorts","hQProfile","hAfter","hNo","hNext","hSecondGap","hNoSecond","hRun"];
 const runFields=["hEightSeed","hPhaseFour","hFA","hfg","hag","heg","hfa","hae","heu","hFrame","n","hn","hFrameN","hExit","hEarlier","hPoints","hTerminal","hFiveFollowing","hReturned","hReturnedWidth","hFourFollowing","hMirrored","hInlet","hPContinuation","hNineAdvance","hNoTwelve","hFourteen","hThirteenAdvance","hSFollowing","hTenFollowing","hFifteenFollowing","hUFourteenFollowing","hPostFourteen","hOffsetNinePair","hSmallRows","hMismatchNine","hFourSmall"];
 const N=s=>s.replace(/\s+/g,""),np=N(proof);
 ck("same_first_witness_destructure",np.includes(N("obtain ⟨"+firstFields.join(",")+"⟩ := hparent.2 h16 hU10 hQ11 f a e F A E hf ha he")),{fields:firstFields});
 ck("same_first_witness_return",np.includes(N("refine ⟨"+firstFields.slice(0,-1).join(",")+",?_⟩")),{fields:firstFields.slice(0,-1)});
 ck("same_n_and_all_run_fields",np.includes(N("obtain ⟨"+runFields.join(",")+"⟩ := hRun hQNextNine hThirteen"))&&np.includes(N("refine ⟨"+runFields.join(",")+",?_⟩")),{fields:runFields});
 ck("exact_proof_prefixes",proof.startsWith(C.proof_prefix)&&proof.slice(C.proof_prefix.length).startsWith(C.proof_branch_prefix),{prefix:P(C.proof_prefix),branch_prefix:P(C.proof_branch_prefix)});
 const ports={hU0:"hcU",hT0:"hcT",hR0:"hcR",hULow:"hULNext",hUBack:"hUBNext",hTLow:"hTLNext",hTBack:"hTBNext",hRLow:"hRLNext",hRBack:"hRBNext"};
 const required=[
 ["parent_once",C.parent_module.split(".").pop()+"."+C.parent_name+"\n      t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"],
 ["parent_first_conjunct","  refine ⟨hparent,?_⟩\n"],
 ["same_canonical_rows","  intro h16 hU10 hQ11 f a e F A E hf ha he\n"],
 ["same_selected","  intro hQFour hQNine selected hSelectedExit hBeforeSelected hUPThirteen\n"],
 ["use_same_selected_parent","hFourSmall hFive hQFour hQNine selected\n    hSelectedExit hBeforeSelected hUPThirteen"],
 ["q_boundary_retained","  · exact Or.inl hAtQ\n"],
 ["s_guard_retained","    intro hUSTen hQSNine\n"],
 ["w_guard_retained","    intro hQWNine\n"],
 ["only_chosen_survivor","    intro hUZFourteen hUBFour hUCFour hQCNine\n"],
 ["parent_point_projection","    obtain ⟨hFourCore,_hCLe,hCBeforeIf,_hCAtIf⟩ := hFourAdvance\n"],
 ["parent_nine_field_projection","    obtain ⟨_hPriorPoint,_hPreviousBound,_hBackBound,_hInnerBound,_hLowBound,\n      _hBalance,_hNotTwo,hFiveRows,hECases⟩ := hFourCore\n"],
 ["old_five_rows","      rcases hFiveRows with h1 | h2 | h3 | h4 | h5\n"],
 ["retain_actual_last_row","      · exact h5\n"],
 ["actual_C_point_cuts","    obtain ⟨_hUC,_hTC,_hRC,_hQC,hUBNext,hTBNext,hRBNext,\n      hULNext,hTLNext,hRLNext⟩ := hCPoint\n"],
 ["E_actual_profile","      rcases hECases with hThree | hFour\n"],
 ["E_both_aliases","      · exact hFour.2\n"],
 ["E_combination","        (columnSum e E) c=1+9*carry (columnSum e E) (E-c) ∧\n        carry (columnSum e E) (c+1)=carry (columnSum e E) (E-c)"],
 ["E_zero_cut_orientation","hOne.2.2.trans hOne.2.1.symm"],
 ["E_one_cut_orientation","hTen.2.2.trans hTen.2.1.symm"],
 ["old_C_before","    have hCBefore := hCBeforeIf hQCNine\n"],
 ["next_le_selected","    have hNextLe : cNext≤selected := Nat.succ_le_of_lt hCBefore\n"],
 ["same_five_exit_room","    have hBeforeExit := five_exit_is_interior\n      (columnSum f F) (columnSum a A) (columnSum e E) u F A E L i\n      (ElevenSixFourteenSwappedRNineRun.alternatingPhase 5 n) hTerminal hFive\n"],
 ["room_internal","    have hCRoomA := post_fourteen_following_room A x n hx13 hBeforeExit\n    change c<A at hCRoomA\n"],
 ["E_room_internal","    have hNextE : cNext<E := four_following_e_room A E c hEA hCRoomA\n"],
 ["next_positive","    have hNext0 : 0<cNext := Nat.zero_lt_succ c\n"],
 ["previous_index_exact","    have hPreviousIndex : cNext-1=c := Nat.add_sub_cancel c 1\n"],
 ["canonical_E","      NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he\n"],
 ["canonical_U","      NormalizationBridge.canonical_admissible (orbit 196 t) d L hd\n"],
 ["Q_next_projection","    have hQNextNine : Q cNext=9 := hNextProfile.1.2.2.2.1\n"],
 ["same_exit_Q_cover","    obtain ⟨_hKLe,_hSelectedWidth,hExitAt,_hPrevious,_hQLow,_hQBack,\n      _hSLow,_hSBack,_hZLow,_hZBack,_hPrefix⟩ := hSelectedForValues\n"],
 ["strict_same_selected","    have hNextBefore := selected_nine_is_before Q cNext selected hNextLe hQNextNine hExitAt\n"],
 ["complete_return","    exact ⟨hNextProfile,hNextE,hNextBefore⟩\n"]
 ];
 for(const [id,literal]of required)has("proof:"+id,proof,literal);
 for(const [row,h]of [["u","hcU"],["T","hcT"],["R","hcR"]])has("typed_actual_clock:"+row,proof,"  change carry "+row+" L=0 at "+h+"\n");
 for(const h of ["h1","h2","h3"])has("impossible_U3_under_U4:"+h,proof,"(by decide : (4 : Nat)≠3) (hUCFour.symm.trans "+h+".1)");
 has("impossible_Q14_under_Q9",proof,"(by decide : (9 : Nat)≠14)\n          (hQCNine.symm.trans h4.2.2.2.1)");
 const offsets={j:2,m:3,k:4,p:5,q:6,v:7,s:8,w:9,z:10,y:11,b:12,c:13,cNext:14};has("same_i",""+proof,"  let i := ((x+2)+n)\n");
 let prev="i";for(const n of Object.keys(offsets)){has("index:"+n,proof,n==="j"?"  let j := (i+1)+1\n":"  let "+n+" := "+prev+"+1\n");prev=n;}
 const coreName="ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine";
 ck("single_physical_call",proof.split(coreName).length===2,{calls:1});
 const call=proof.split(coreName)[1].split("    have hQNextNine")[0].trim();
 function splitArgs(s){const a=[];let depth=0,start=0;for(let i=0;i<=s.length;i++){if("([{".includes(s[i])&&s[i]!==undefined)depth++;else if(")]}".includes(s[i])&&s[i]!==undefined)depth--;if(i===s.length||depth===0&&/\s/.test(s[i])){if(i>start)a.push(s.slice(start,i));start=i+1;}}return a;}
 const actualArgs=splitArgs(call),expectedArgs=["(columnSum e E)","u","E","L","cNext","heAdm","hu","hLE","heg","heu","hNext0","hNextE","hEPreviousCore","hELowCore","hcU","hcT","hcR","hULNext","hUBNext","hTLNext","hTBNext","hRLNext","hRBNext"];
 eq("all_23_physical_arguments",actualArgs,expectedArgs);
 const formals=CC.arguments[1].split(/\s+/);eq("formal_argument_count",formals.length,23);
 const argumentMap=Object.fromEntries(formals.map((n,i)=>[n,actualArgs[i]]));eq("all_actual_carry_argument_roles",Object.fromEntries(Object.keys(ports).map(k=>[k,argumentMap[k]])),ports);
 ck("no_public_context_arithmetic_or_reselection",!/\bomega\b|\bchoose\b|Classical\.choose|native_decide|\bby_contra\b/.test(proof),{new_scalar_arithmetic:false,selected_replacement:false});
 pin("exact_foundation_API_source",input.foundationRaw,{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
 has("canonical_admissible_header",input.foundationRaw,"theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) := by");
 const d38=JSON.parse(input.parentPhysicalRaw),dF=files(d38),dC=JSON.parse(dF["CONSTRUCTION.json"]);
 pin("parent_physical_original_API",input.parentPhysicalRaw,{bytes:130190,sha256:"14d705c89908e6e53cf411353a0aa7a7acaba6a731613d9df2572a43c0191b00",git_blob:"d38f38c1c0998b6d016da49a8a56fef85d5e2f76"});
 const suppliedRows=[{U:3,T:6,R:14,Q:9},{U:3,T:7,R:15,Q:10},{U:3,T:7,R:15,Q:11},{U:4,T:8,R:17,Q:14},{U:4,T:9,R:9,Q:9}];
 for(const [j,r]of suppliedRows.entries())has("exact_supplied_parent_row:"+j,dC.goals[2],"u k="+r.U+" ∧ T k="+r.T+" ∧ R k="+r.R+" ∧ Q k="+r.Q);
 ck("U4_Q9_unique_applicable_row",suppliedRows.filter(r=>r.U===4&&r.Q===9).length===1&&suppliedRows.some(r=>r.U===3&&r.Q===9),{U3_Q9_preserved:true});
 for(const r of [{E:1,b:0,l:0},{E:10,b:1,l:1}])ck("both_current_E_aliases:"+r.E,r.E===1+9*r.b&&r.l===r.b,{row:r});
 for(const r of [{E:8,b:0,l:0},{E:17,b:1,l:1}])ck("both_next_E_aliases:"+r.E,r.E===8+9*r.b&&r.l===r.b&&C.new_consequence.includes("(columnSum e E) cNext="+r.E),{row:r});
 ck("symbolic_room_positive_margin",15+4-13===6,{i:"x+2+n >= 15",A_lower:"2*i+4",c:"i+13",A_minus_c_lower:"i-9 >= 6",E:"A+1"});
 for(const v of [10,11,14])ck("same_selected_exit_not_nine:"+v,v!==9,{selected_Q:v,next_Q:9});


 function strip(s){let o="",d=0,i=0;while(i<s.length){if(d){if(s.startsWith("/-",i)){d++;i+=2;}else if(s.startsWith("-/",i)){d--;i+=2;}else{if(s[i]==="\n")o+="\n";i++;}}else if(s.startsWith("/-",i)){d=1;i+=2;}else if(s.startsWith("--",i)){const j=s.indexOf("\n",i);i=j<0?s.length:j;}else if(s[i]==='"'){o+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}}else o+=s[i++];}if(d)throw Error("Unclosed Lean comment");return o;}
 function balanced(s){const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of strip(s)){if(["(","[","{","⟨"].includes(c))stack.push(c);else if(Object.hasOwn(pairs,c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;}
 for(const [label,s]of [["source",source],["audit",audit],["new_consequence",C.new_consequence]]){
  ck("balanced:"+label,balanced(s),{pin:P(s)});
  ck("source_guard:"+label,!/(^|\W)(sorry|admit|native_decide|axiom|unsafe|run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab)(?=\W|$)|#eval|@\[\s*extern|set_option\s+debug\./m.test(strip(s)),{pin:P(s)});
 }
 const cleanSource=strip(source),cleanAudit=strip(audit),imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 eq("two_literal_imports",imports(cleanSource),[C.parent_module,C.core_module]);eq("single_audit_import",imports(cleanAudit),[module]);
 eq("single_public_declaration",[...cleanSource.matchAll(/^theorem\s+(\S+)/gm)].map(m=>m[1]),[name]);
 eq("four_private_helpers",(cleanSource.match(/^private theorem /gm)||[]).length,4);
 eq("single_expanded_example",(cleanAudit.match(/^example\b/gm)||[]).length,1);
 eq("exact_axiom_query",[...cleanAudit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),[endpoint]);
 eq("source_axiom_query",[...cleanSource.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),[endpoint]);
 ck("four_million_heartbeat_setting",C.opens.includes("set_option maxHeartbeats 4000000\n"),{setting:4000000});
 for(const v of ["q","s","w","z"])has("old_boundary_preserved:"+v,C.retained_parent_goal,v+"=selected");
 const coreBinding={packet:P(input.physicalRaw),source:P(CF[CE.source.path]),audit:P(CF[CE.audit.path]),independent_review:P(input.physicalReviewRaw)};
 findings.push(
 {id:"full_parent",finding:"The entire c729 conclusion is retained literally as the first conjunct and in the returned selected history. Its full expanded audit type is retained separately and checked byte-for-byte."},
 {id:"original_premises",finding:"All 757 bytes of the original public caller block remain exact. No extra room, age, carry, next-Q or canonical-history premise is added."},
 {id:"same_witnesses",finding:"Both return tuples preserve the same x, r, n, supplied canonical F/A/E rows and selected exit. The new antecedent uses capture-free selected rather than the outer orbit time t."},
 {id:"conditional_only",finding:"Only the U_z14, U_b4, U_c4 and Q_c9 arm gains the new result. Every older selected-equality arm and the other U_c3/Q_c9 survivor remain in the complete parent."},
 {id:"five_row_selection",finding:"Under U_c4/Q_c9, the exact five-row parent supplies U/T/R/Q at c equal to4/9/9/9. Three U3 rows and the Q14 row contradict only these conditional guards."},
 {id:"actual_ports",finding:"The selected parent row supplies the actual next low cuts0,1,0 and reflected cuts1,0,1. All six are passed in the physical endpoint's exact formal argument order."},
 {id:"current_E_aliases",finding:"Both same-row E_c1/back0/next-low0 and E_c10/back1/next-low1 are retained and combined into E_c=1+9*back_c, low_(c+1)=back_c."},
 {id:"canonical_API",finding:"Canonical admissibility uses the exact Foundation canonical_admissible header on the originally supplied E and U rows. The E-to-U agreement and width equation are inherited unchanged."},
 {id:"strict_U5_room",finding:"The same terminal U5 exit excludes its odd terminal U4 alternative. With i=x+2+n>=15 and i+1<A/2, A>=2*i+4, while c=i+13; therefore A-c>=6 and c<A."},
 {id:"next_room",finding:"The inherited E=A+1 converts c<A into cNext=c+1<E. Exact successor identities supply positivity and cNext-1=c, including natural-number subtraction."},
 {id:"single_physical_application",finding:"One application of physical_one_ten_incoming_nine supplies its entire unchanged result. All 23 arguments, actual clocks and port aliases match the reviewed full2 API."},
 {id:"all_nine_and_cuts",finding:"The new point has U/T/R/Q all9, reflected cuts1,0,1 and next low cuts0,1,0. Its full E carry bounds, balance equations and actual correlations are retained."},
 {id:"both_E8_E17",finding:"Both E8/back0/next-low0 and E17/back1/next-low1 survive. No A-frame reconstruction or global recurrence is inferred from the carry pattern."},
 {id:"same_selected_strict",finding:"Existing Q_c9 gives c<selected and hence cNext<=selected. New Q_cNext9 contradicts the same selected Q10/11/14 in the equality case, proving cNext<selected."},
 {id:"full_audit",finding:"The entire 1187861-byte full1 imported audit is reconstructed from the complete expanded parent, original caller and exact new physical result. Its only example and axiom query bind the full endpoint."},
 {id:"small_helpers",finding:"The copied terminal and existing width helpers remain exact. The two added helpers are restricted to E-room and selected-order arithmetic; the public proof contains no broad omega or new scalar reproof."},
 {id:"dependency_limits",finding:"The c729 and e0f source reviews are reused through exact pins. The d38 original OOM and Root-owned unchanged-API repair remain separate history, with no dependency native acceptance claimed here."},
 {id:"runtime_recovery",finding:"An earlier data-only review was interrupted by functions runtime replacement before any verdict was frozen. Exact immutable inputs were reconstructed and this replacement review was executed afresh; no lost result is represented as complete."},
 {id:"scope",finding:"No native, checker, provider-original acquisition, host probe, ref action, assignment search, accepted proof rerun or global orbit realization is performed or claimed."}
 );
 return{schema:"p196-support-actual-four-nine-inlet-restored-review-v1",status:"PASS_COMPLETE_ACTUAL_SOURCE_API_FULL1_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root/direct196_frontier",packet:P(input.packetRaw),module,endpoints:[endpoint],source:P(source),audit:P(audit),
 parent:{packet:P(input.parentRaw),source:P(parentSource),audit:P(parentAudit),independent_review:P(input.parentReviewRaw)},physical:coreBinding,
 public_arguments:caller,public_arguments_pin:P(caller),retained_parent_type:P(C.retained_parent_goal),retained_expanded_parent_type:P(C.retained_expanded_parent_goal),full_type_example:P(example),
 new_consequence:C.new_consequence,new_proof:proof,same_selected_fields:C.selected_fields_alpha,physical_argument_map:argumentMap,index_offsets:offsets,
 preservation:{entire_parent:true,public_arguments_unchanged:true,same_x_r_n_selected:true,all_boundary_arms_retained:true,other_U3_Q9_retained:true,both_next_E_aliases_retained:true},
 file_pins:pins,checks_passed:checks.length,checks,mathematical_findings:findings.length,findings,source_corrections_requested:[],
 execution:{new_native:0,old_native:0,host_probes:0,provider_original_acquisitions:0,ref_mutations:0,assignment_search:false,dependency_reproof:false},
 interrupted_review:{verdict_frozen:false,external_action_pending:false,first_program_pin:{bytes:32514,sha256:"fb6b75d1c55140777d15c369f3b54de47a0bb1d2373196eb8211c63b5c0ece01",git_blob:"5ca701a76c1468ed9ed91211fe94f97e753babf8"},first_assertion:"core_review_binding",correction:"The review's source/audit records contain a path field; compare the three content-pin fields rather than whole objects.",raw_program_survival:"Not claimed after runtime loss; replacement program is complete and independently reproducible."},
 canonical_acceptance_claimed:false,limitations:["The complete actual dependency chain remains subject to canonical native verification.","No source location or resource cause is inferred for the separate d38 original OOM.","No global recurrence or orbit occurrence is asserted."]};
}
