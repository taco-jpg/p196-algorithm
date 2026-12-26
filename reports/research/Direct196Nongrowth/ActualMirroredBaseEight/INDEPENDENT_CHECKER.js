export function reviewActualBaseEight(I,H) {
 const pin=s=>{const b=H.utf8(s);return {bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)}};
 const checks=[];
 const ck=(name,ok,evidence)=>{checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});};
 const equalPin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const np=s=>s.replace(/\s+/g,"").trim();
 const lex=s=>(s.match(/[\p{L}\p{N}_']+|[^\s]/gu)||[]).join("\u0000");
 const eq=(name,a,b)=>ck(name,a===b,{actual:pin(a),expected:pin(b)});
 function top(s,op){let d=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(d===0&&s.startsWith(op,i))return i;}return -1;}
 function strip(s){s=s.trim();while(s.startsWith("(")){let d=0,j=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"&&--d===0){j=i;break;}}if(j!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function split(s,op){s=strip(s);const out=[];for(;;){const k=top(s,op);if(k<0){out.push(s.trim());return out;}out.push(s.slice(0,k).trim());s=s.slice(k+op.length);}}
 function noLets(s){s=strip(s);while(s.startsWith("let ")){s=strip(s.slice(s.indexOf("\n")+1));}return s;}
 function binders(s){const out=[];for(let i=0;i<s.length;){if(s[i]!=="("&&s[i]!=="{"){i++;continue;}const st=i,o=s[i],cl=o==="("?")":"}";let d=1;for(i++;i<s.length&&d;i++){if(s[i]===o)d++;if(s[i]===cl)d--;}const g=s.slice(st+1,i-1),k=top(g,":");if(k<0)throw Error("Binder missing colon");for(const name of g.slice(0,k).trim().split(/\s+/))out.push({name,type:g.slice(k+1).trim()});}return out;}
 function clean(s){let o="",i=0,d=0;while(i<s.length){if(d){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else i++;continue;}if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}if(s[i]==='"'){i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}continue;}o+=s[i++];}if(d)throw Error("Unclosed comment");return o;}
 function pub(source,name){const tag="\ntheorem "+name+"\n",start=source.indexOf(tag);if(start<0||source.indexOf(tag,start+1)>=0)throw Error("Unique public declaration");const d=source.slice(start+tag.length),k=top(d," := by\n");if(k<0)throw Error("Top-level proof boundary");const st=d.slice(0,k),colon=top(st," :\n");if(colon<0)throw Error("Public colon");return {arguments:st.slice(0,colon),goal:st.slice(colon+3),proof:d.slice(k+7,d.indexOf("\n#print axioms "))};}
 function inverse(name,value,from,to,expected){const n=value.split(from).length-1;ck(name+" unique span",n===1,{occurrences:n});eq(name+" exact inverse",n===1?value.replace(from,to):value,expected);}
 function argsOf(s){let out=[],d=0,start=-1;for(let i=0;i<=s.length;i++){const ch=s[i]||" ";if(start<0&&!/\s/.test(ch))start=i;if("([{⟨".includes(ch))d++;if(")]}⟩".includes(ch))d--;if(d===0&&/\s/.test(ch)&&start>=0){out.push(s.slice(start,i));start=-1;}}return out;}
 const packet=JSON.parse(I.packetRaw),manifest=JSON.parse(I.manifestRaw),F=Object.fromEntries(Object.entries(packet.files).map(([k,v])=>[k,v.content]));
 ck("whole 11-part source packet pin",equalPin(pin(I.packetRaw),{bytes:17074668,sha256:"17573b95d5eeee5b3702e46eb5071eaac93ad03671f1118e9766c6f3bc672636",git_blob:"4203f932a685863a4ab136d65192c565530efdae"}));
 ck("genuine transfer manifest pin",equalPin(pin(I.manifestRaw),{bytes:17150,sha256:"932f422b1adc59545233881e980cc7f7e57e8d6ecc79c4e5fb27f28c854c6155",git_blob:"ea97d591394de4d09de7732cf33979f9ce4a4f8a"}));
 ck("full packet is computed identity only",manifest.full_blob_created===false&&manifest.full_packet.full_blob_created===false);
 ck("complete 35-file inventory",Object.keys(F).length===35&&Object.keys(manifest.files).length===35);
 const filePins={};
 for(const [path,d] of Object.entries(packet.files)){filePins[path]=pin(d.content);ck("exact packet and manifest leaf: "+path,equalPin(filePins[path],d)&&equalPin(filePins[path],manifest.files[path]));}
 const c=JSON.parse(F["CONSTRUCTION.json"]),m=JSON.parse(F["ENDPOINTS.json"]),old=JSON.parse(I.parentConstructionRaw),pc=JSON.parse(F["context/BaseEightReturn.CONSTRUCTION.json"]);
 const source=F[m.source.path],audit=F["ImportedAudit.lean.txt"],d=pub(source,c.name),parentD=pub(F["context/Parent.lean.txt"],old.name),coreD=pub(F["context/BaseEightReturn.lean.txt"],pc.endpoints[0].name);
 ck("current module, single endpoint and full1 metadata",packet.module===c.module&&m.module===c.module&&packet.full_endpoints===1&&m.endpoints.length===1&&m.endpoints[0]===c.module+"."+c.name);
 ck("current source descriptor",equalPin(pin(source),m.source));
 ck("current complete expanded audit descriptor",equalPin(pin(audit),m.audit));
 eq("held immediate parent source",F["context/Parent.lean.txt"],I.parentSource);
 eq("held immediate parent expanded audit",F["context/ParentAudit.lean.txt"],I.parentAudit);
 eq("held physical base8 packet",F["context/BaseEightReturn.SOURCE_PACKET.json"],I.physicalPacketRaw);
 const phys=JSON.parse(I.physicalPacketRaw),physicalFiles=Object.fromEntries(Object.entries(phys.files).map(([k,v])=>[k,v.content]));
 ck("physical context contains all 19 exact files",Object.keys(physicalFiles).length===19);
 eq("physical source copied from held reviewed packet",F["context/BaseEightReturn.lean.txt"],physicalFiles["ElevenFiveFourMirroredEightOneBaseEightReturn.lean.txt"]);
 eq("physical full audit copied from held reviewed packet",F["context/BaseEightReturnAudit.lean.txt"],physicalFiles["ImportedAudit.lean.txt"]);
 eq("physical construction copied from held reviewed packet",F["context/BaseEightReturn.CONSTRUCTION.json"],physicalFiles["CONSTRUCTION.json"]);
 eq("physical endpoint metadata copied from held reviewed packet",F["context/BaseEightReturn.ENDPOINTS.json"],physicalFiles["ENDPOINTS.json"]);
 ck("held parent PASS146+19 record",equalPin(pin(I.parentReviewRaw),{bytes:52234,sha256:"154bac2aef0df3189184237d19a742b790861e4efffe93a3e0f8cc250415f48f",git_blob:"1b9345b1743aac783d0cab31d698c8318d825726"}));
 ck("held physical PASS102+19 record",equalPin(pin(I.physicalReviewRaw),{bytes:61554,sha256:"1c9ace53a8e9f571a06a97798c7b9b9a57eda07f65fa2dfe7fac9b98d6ba4ef2",git_blob:"cd3b86e0d3fdec69fd45b7cd4bb20999d6b88e57"}));
 const a=binders(d.arguments),pa=binders(parentD.arguments);
 eq("complete original public arguments",d.arguments,parentD.arguments);
 eq("construction caller block",c.original_public_arguments,d.arguments);
 ck("exact 13 public argument names",a.map(x=>x.name).join(" ")==="t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal");
 ck("no added public room, future U9, carry or selected premise",a.length===13&&JSON.stringify(a)===JSON.stringify(pa));
 eq("entire parent statement retained as first conjunct",c.retained_parent_goal,parentD.goal);
 eq("entire parent goal reconstructed from preceding construction",c.retained_parent_goal,"    ("+old.retained_parent_goal+") ∧\n"+old.added_conclusion);
 eq("entire expanded parent statement reconstructed",c.retained_expanded_parent_goal,"    ("+old.retained_expanded_parent_goal+") ∧\n"+old.expanded_added_conclusion);
 eq("full public goal",d.goal,"    ("+c.retained_parent_goal+") ∧\n"+c.added_conclusion);
 eq("public proof extracted at balanced declaration boundary",d.proof,c.public_proof);
 const rendered="import "+c.parent_module+"\nimport "+c.core_module+"\n\n"+c.module_comment+"\nnamespace "+c.module+"\n"+c.opens+c.copied_helpers+c.new_helpers+"\ntheorem "+c.name+"\n"+c.original_public_arguments+" :\n    ("+c.retained_parent_goal+") ∧\n"+c.added_conclusion+" := by\n"+c.public_proof+"\n#print axioms "+c.module+"."+c.name+"\nend "+c.module+"\n";
 eq("independent complete source renderer",rendered,source);
 eq("source settings and opened parent APIs unchanged",c.opens,old.opens);
 ck("exact two source imports",clean(source).split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+c.parent_module+"\nimport "+c.core_module);
 const ae="example\n"+c.original_public_arguments+" :\n    ("+c.retained_expanded_parent_goal+") ∧\n"+c.expanded_added_conclusion+" := by\n  exact "+c.module+"."+c.name+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 eq("complete full1 imported example",m.type_examples[0],ae);
 eq("independent audit renderer",m.audit_header+ae+"\n#print axioms "+c.module+"."+c.name+"\n",audit);
 eq("trimmed example runtime audit renderer",m.audit_header+m.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n#print axioms "+c.module+"."+c.name+"\n",audit);
 ck("one imported example and one axiom query",m.type_examples.length===1&&(audit.match(/^#print axioms /gm)||[]).length===1&&(audit.match(/^example$/gm)||[]).length===1);
 const pae=JSON.parse(I.parentMetadataRaw).type_examples[0]; const pak=top(pae," := by\n"), pac=top(pae.slice(0,pak)," :\n"); eq("literal inherited full audit result",c.retained_expanded_parent_goal,pae.slice(pac+3,pak));
 const qualify=s=>s.replace(/(?<![\w.])MirroredInletFourRows\b/g,"ElevenFiveFourMirroredNext.MirroredInletFourRows");
 const spec=(s,variable,value)=>qualify(s).replace(/\b(a|e|v|z)\b/g,n=>n==="a"?"(columnSum a A)":n==="e"?"(columnSum e E)":n===variable?value:n);
 for(const [name,actual,expected] of [
  ["complete core result",c.specialized_core_goal,spec(pc.endpoints[0].goal,"v","(cNext+6)")],
  ["complete expanded core result",c.expanded_specialized_core_goal,spec(pc.endpoints[0].expanded_goal,"v","(cNext+6)")],
  ["complete incoming result",c.specialized_incoming_goal,spec(pc.specialized_incoming_goal,"z","(cNext+8)")],
  ["complete expanded incoming result",c.expanded_specialized_incoming_goal,spec(pc.expanded_specialized_incoming_goal,"z","(cNext+8)")],
  ["complete guarded pair result",c.specialized_pair_goal,spec(pc.specialized_range_goal,"z","(cNext+8)")],
  ["regular base8 frame",c.regular_frame,spec(pc.regular_frame,"z","(cNext+8)")],
  ["exceptional A9 frame",c.exceptional_frame,spec(pc.exceptional_frame,"z","(cNext+8)")]])eq("capture-avoiding specialization: "+name,actual,expected);
 const guard=(core,incoming)=>"(u (cNext+7)=9 → cNext+8<A ∧ cNext+9<A ∧ cNext+9≤selected ∧ ("+core+") ∧ ((cNext+9=selected ∧ (Q (cNext+9)=10 ∨ Q (cNext+9)=11 ∨ Q (cNext+9)=14)) ∨ (cNext+9<selected ∧ ((("+c.regular_frame+") ∧ ("+incoming+") ∧ (u (cNext+9)=9 → cNext+10<A ∧ cNext+10<selected ∧ ("+c.specialized_pair_goal+"))) ∨ ("+c.exceptional_frame+")))))";
 ck("new source guard exact logical token structure",lex(c.base_eight_guard)===lex(guard(c.specialized_core_goal,c.specialized_incoming_goal)));
 ck("new expanded guard exact logical token structure",lex(c.expanded_base_eight_guard)===lex(guard(c.expanded_specialized_core_goal,c.expanded_specialized_incoming_goal)));
 for(const pre of ["","expanded_"]){
  eq(pre+"previous U12 guard retained",c[pre+"prior_twelve_guard"],old[pre+"twelve_guard"]);
  inverse(pre+"new guard",c[pre+"new_guard"],"("+old[pre+"twelve_guard"]+") ∧\n       "+c[pre+"base_eight_guard"],old[pre+"twelve_guard"],old[pre+"new_guard"]);
  inverse(pre+"conditional profile",c[pre+"new_conditional_profile"],c[pre+"new_guard"],old[pre+"new_guard"],old[pre+"new_conditional_profile"]);
  inverse(pre+"new consequence",c[pre+"new_consequence"],c[pre+"new_conditional_profile"],old[pre+"new_conditional_profile"],old[pre+"new_consequence"]);
  inverse(pre+"retained witness piece",c[pre+"new_piece"],old[pre+"new_consequence"]+" ∧\n"+c[pre+"new_consequence"],old[pre+"new_consequence"],old[pre+"new_piece"]);
  inverse(pre+"added conclusion",c[pre+"added_conclusion"],c[pre+"new_piece"],old[pre+"new_piece"],old[pre+"added_conclusion"]);
 }
 const splitAt=s=>s.slice(0,s.indexOf("  intro hFive\n"));
 const prefix=splitAt(old.public_proof)
  .replace(old.parent_module.split(".").pop()+"."+old.parent_name,c.parent_module.split(".").pop()+"."+c.parent_name)
  .replace("hEightOneNineFollowing⟩ :=","hEightOneNineFollowing,hEightOneTwelveExit⟩ :=")
  .replace("hEightOneNineFollowing,?_⟩","hEightOneNineFollowing,hEightOneTwelveExit,?_⟩");
 eq("same original canonical rows and x/r/n proof prefix",splitAt(c.public_proof),prefix);
 const oldLane=old.public_proof.slice(old.public_proof.indexOf("  intro hFive\n"),old.public_proof.indexOf("      rcases hCurrentBranch"));
 const newLane=c.public_proof.slice(c.public_proof.indexOf("  intro hFive\n"),c.public_proof.indexOf("      rcases hCurrentBranch"));
 eq("all preceding selected branches reused literally",newLane,oldLane.replace("hEightOneNineFollowing hFive","hEightOneTwelveExit hFive"));
 const body=clean(c.public_proof);
 ck("parent call once and same 13 arguments",body.includes(c.parent_module.split(".").pop()+"."+c.parent_name+"\n      t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal")&&body.split(c.parent_name).length===2);
 ck("whole immediate parent retained",body.includes("refine ⟨hparent,?_⟩"));
 ck("same selected variable and original certificate",body.includes("intro hQFour hQNine selected hSelectedExit hBeforeSelected hUPThirteen")&&!/\b(?:choose|choose_spec)\b/.test(body));
 ck("same x/r/n returned without replacement",body.includes("refine ⟨hL30,x,r,hxr,hx13,hcenter,hr")&&body.includes("n,hn,hFrameN,hExit,hEarlier,hPoints"));
 ck("old selected equality alternatives retained",["exact Or.inl hAtQ","exact Or.inl hAt","exact Or.inl hAtCurrent"].every(s=>body.includes(s)));
 ck("old current U9 and U12 fields retained",body.includes("⟨hCurrentBefore,hEightOne,hFollowingNine,hFollowingTwelve,?_⟩"));
 ck("new current U9 remains an implication",body.includes("intro hUNineAt")&&c.base_eight_guard.startsWith("(u (cNext+7)=9 →"));
 ck("physical canonical admissibility uses same three supplied words",["canonical_admissible (orbit 196 (t-2)) a A ha","canonical_admissible (orbit 196 (t-1)) e E he","canonical_admissible (orbit 196 t) d L hd"].every(s=>body.includes(s)));
 ck("all three actual nongrowth aliases normalized",["change carry u L=0 at hcU","change carry T L=0 at hcT","change carry R L=0 at hcR"].every(s=>body.includes(s)));
 ck("original literal six-entry prefix only",body.includes("[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp"));
 ck("actual T-low2 derived from original u0/u1",body.includes("initial_successor_low_two u L huAdm hL hcU\n          hFirstPrefix.1 hSecondPrefix.1"));
 ck("first extra room uses T reflected zero at same actual column",body.includes("returned_twelve_room T A E L (cNext+8)\n          hEA hLE hZRoom hTLowTwo hNextTBack"));
 ck("future point initially bounded by selected, not forced strict",body.includes("have hPLe : cNext+9≤selected := Nat.succ_le_of_lt hZBefore"));
 ck("previous E8 chosen under existing E8 guard",body.includes("eight_not_seventeen ((columnSum e E) (cNext+6)) hEEight hSeventeen.1"));
 ck("Q current derived from retained prefix at offset17",body.includes("have hKToCurrent : k≤cNext+7 := Nat.le_add_right k 17")&&body.includes("hSelectedPrefix (cNext+7) hKToCurrent hCurrentBefore"));
 const start=body.indexOf("ElevenFiveFourMirroredEightOneBaseEightReturn.physical_eight_one_base_eight_return");
 const call=body.slice(start+"ElevenFiveFourMirroredEightOneBaseEightReturn.physical_eight_one_base_eight_return".length,body.indexOf("\n        refine ⟨hZRoom",start));
 const actualArgs=argsOf(call),expectedArgs=["(columnSum a A)","(columnSum e E)","u","A","E","L","(cNext+6)","haAdm","heAdm","huAdm","hEA","hLE","hag","heg","hae","heu","hCurrentRoom","hEEight","hEBack","hELow","hABase","hALow","hcU","hcT","hcR","hULow","hUBack","hTLow","hTBack","hRLow","hRBack","hQCurrent","hZRoom"];
 const coreBinders=binders(coreD.arguments);
 ck("exact 33 physical endpoint arguments and order",JSON.stringify(actualArgs)===JSON.stringify(expectedArgs)&&coreBinders.length===33,{arguments:actualArgs,parameter_names:coreBinders.map(x=>x.name)});
 ck("physical supplier called exactly once",body.split("physical_eight_one_base_eight_return").length===2);
 ck("whole physical result returned",body.includes("refine ⟨hZRoom,hFollowingRoom.1,hPLe,hBaseCore,?_⟩"));
 ck("new equality branch explicitly returns inherited exit10/11/14",body.includes("by_cases hAt : cNext+9=selected")&&body.includes("rw [hAt]\n            exact hExitAt")&&body.includes("exact Or.inl ⟨hAt,hAtValues⟩"));
 ck("strict order follows only after disequality",body.includes("strict_of_le_ne (cNext+9) selected hPLe hAt"));
 ck("next Q9 uses same prefix at offset19",body.includes("Nat.le_add_right k 19")&&body.includes("hSelectedPrefix (cNext+9) hKToP hPBefore"));
 ck("regular versus exceptional split is whole core split",body.includes("hBaseCore.2 hUNineAt")&&body.includes("rcases hBaseBranches with ⟨hFrame,hIncomingAt,hPairAt⟩ | hExceptional"));
 ck("regular incoming requires internally derived room and Q9",body.includes("hIncomingAt hFollowingRoom.1 hQNext")&&body.includes("refine Or.inl ⟨hFrame,hIncomingProfile,?_⟩"));
 ck("second U9 remains explicit conclusion-side guard",body.includes("intro hUFirstNine")&&c.base_eight_guard.includes("u (cNext+9)=9 → cNext+10<A"));
 ck("second actual T reflected zero from whole incoming rows",body.includes("nine_next_ports u L (cNext+9) hFollowingRows hUFirstNine"));
 ck("second room uses same original T-low2 witness",body.includes("returned_twelve_room T A E L (cNext+9)\n              hEA hLE hFollowingRoom.1 hTLowTwo hTBSecond"));
 ck("guarded pair receives derived room and only explicit U9",body.includes("hPairAt hSecondRoom.1 hUFirstNine"));
 ck("second all-nine projection preserves Q9",body.includes("hPair.1.2.2.1")&&body.includes("have hQSecond : Q (cNext+10)=9 := hSecondAllNine.2.2.2.1"));
 ck("terminal strictness uses original selected exit cover",body.includes("selected_nine_is_before Q (cNext+10) selected\n              hSecondLe hQSecond hExitAt"));
 ck("entire pair returned",body.includes("exact ⟨hSecondRoom.1,hSecondBefore,hPair⟩"));
 ck("exceptional E8/A9 carry mismatch returned unchanged",body.includes("exact Or.inr hExceptional")&&np(c.exceptional_frame).includes("carry(columnSumaA)((cNext+8)+1)=1"));
 ck("public proof no broad omega or finite assignment search",!/\b(?:omega|native_decide|interval_cases|decide)\b/.test(body));
 const names=["reflected_carry","nongrowth_equation","initial_successor_low_two","returned_twelve_room","eight_not_seventeen","nine_not_other","nine_next_ports","selected_nine_is_before"],provenance=JSON.parse(F["context/HELPER_PROVENANCE.json"]),helperPins={};
 ck("exact eight copied helper names",JSON.stringify(names)===JSON.stringify(c.copied_helper_names));
 eq("copied helper concatenation",c.copied_helpers,names.map(n=>F["copied/"+n+".lean.txt"]).join(""));
 for(const [ix,n] of names.entries()){
  const s=F["copied/"+n+".lean.txt"];helperPins[n]=pin(s);
  const reference=ix<5?I.parentSource:ix<7?I.pointHelperFiles["copied/"+n+".lean.txt"]:I.selectedHelper;
  ck("literal previously reviewed helper: "+n,ix<5?reference.includes(s):reference===s,{pin:helperPins[n]});
  ck("helper provenance pin: "+n,equalPin(helperPins[n],provenance.entries.find(e=>e.name===n)));
 }
 eq("only new helper is strict Nat order",c.new_helpers,"private theorem strict_of_le_ne (a b : Nat)\n    (hLe : a≤b) (hNe : a≠b) : a<b := by\n  omega\n\n");
 eq("new helper file",F["new/strict_of_le_ne.lean.txt"],c.new_helpers);
 const helper=F["copied/returned_twelve_room.lean.txt"];
 ck("extra room excludes only p+1=A using L-(p+1)=2",helper.includes("have hBoundary : p+1=A := by omega")&&helper.includes("have hIndex : L-(p+1)=2")&&helper.includes("rw [hIndex,hLowTwo] at hBack"));
 const tokens=clean(source);
 ck("protected source syntax guard",!/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|run_tac|run_cmd|implemented_by)\b/.test(tokens));
 ck("one public theorem, nine private helpers",((tokens.match(/^theorem /gm)||[]).length===1)&&((tokens.match(/^private theorem /gm)||[]).length===9));
 ck("guarded source bounds remain exact",tokens.includes("set_option maxRecDepth 100000")&&tokens.includes("set_option maxHeartbeats 4000000")&&!/set_option (?:linter|autoImplicit true)/.test(tokens));
 ck("no imported-source reconstruction or native execution claim",packet.status.startsWith("SOURCE_ONLY")&&m.status==="SOURCE_ONLY"&&manifest.native_execution===false);
 const history=JSON.parse(F["history/STATIC_CHECK_DELTA.json"]);let corrected=F["history/STATIC_CHECK_DRAFT.mjs"];
 for(const [before,after] of history.replacements){if(!corrected.includes(before))throw Error("Author checker history span absent");corrected=corrected.replace(before,after);}
 eq("author verifier-development history reversible",corrected,F["verify_source.mjs"]);
 ck("author checker history leaves source and audit unchanged",history.source_changed===false&&history.audit_changed===false&&history.public_type_changed===false);
 ck("fixed offsets used only as identities",14+7-4===17&&14+9-4===19&&14+8+1===14+9&&14+9+1===14+10);
 ck("only original actual supplied canonical rows",/f a e F A E hf ha he/.test(body)&&!/\b(?:exists|choose|some|of_decide_eq_true)\b/.test(body));
 const callMap=coreBinders.map((b,i)=>({parameter:b.name,type:b.type,actual:actualArgs[i]}));
 return {schema:"p196-independent-actual-base-eight-review-checks-v1",all_checks_pass:checks.every(c=>c.pass),check_count:checks.length,checks,packet:pin(I.packetRaw),manifest:pin(I.manifestRaw),module:c.module,endpoints:m.endpoints,source:pin(source),audit:pin(audit),metadata:pin(F["ENDPOINTS.json"]),file_pins:filePins,public_arguments:a,physical_call:callMap,proof:pin(c.public_proof),retained_parent_goal:pin(c.retained_parent_goal),retained_expanded_parent_goal:pin(c.retained_expanded_parent_goal),added_conclusion:pin(c.added_conclusion),expanded_added_conclusion:pin(c.expanded_added_conclusion),guard:pin(c.base_eight_guard),expanded_guard:pin(c.expanded_base_eight_guard),helper_pins:helperPins,new_helper:pin(c.new_helpers)};
}