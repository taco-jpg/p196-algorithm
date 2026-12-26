export function reviewGuardedBaseTwo(I,H){
const P=s=>{const b=H.utf8(s);return{bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)}},eqp=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const C=[],ck=(name,ok,evidence)=>C.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})}),eq=(name,a,b)=>ck(name,a===b,{actual:P(a),expected:P(b)});
function top(s,op){let d=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;if(")]}⟩".includes(s[i]))d--;if(!d&&s.startsWith(op,i))return i;}return -1;}
function strip(s){s=s.trim();while(s[0]==="("){let d=0,j=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"&&--d===0){j=i;break;}}if(j!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function split(s,op){s=strip(s);const a=[];for(;;){const i=top(s,op);if(i<0){a.push(s.trim());return a;}a.push(s.slice(0,i).trim());s=s.slice(i+op.length);}}
function noLets(s){s=strip(s);while(s.startsWith("let "))s=strip(s.slice(s.indexOf("\n")+1));return s;}
function binders(s){const a=[];for(let i=0;i<s.length;){if(!"({".includes(s[i])){i++;continue;}const st=i,o=s[i],cl=o==="("?")":"}";let d=1;for(i++;i<s.length&&d;i++){if(s[i]===o)d++;if(s[i]===cl)d--;}const v=s.slice(st+1,i-1),k=top(v,":");if(k<0)throw Error("Missing binder colon");for(const n of v.slice(0,k).trim().split(/\s+/))a.push({name:n,type:v.slice(k+1).trim()});}return a;}
function decl(s,name){const tag="theorem "+name+"\n",i=s.indexOf(tag);if(i<0)throw Error("Missing theorem "+name);const t=s.slice(i+tag.length),k=top(t," := by\n"),b=top(t.slice(0,k)," :\n");if(k<0||b<0)throw Error("Declaration boundary");let end=t.indexOf("\n\n",k+7);for(const q of ["\nprivate theorem ","\ntheorem ","\n#print axioms "]){const j=t.indexOf(q,k+7);if(j>=0&&(end<0||j<end))end=j;}return{arguments:t.slice(0,b),goal:t.slice(b+3,k)};}
function args(s){const a=[];let d=0,st=-1;for(let i=0;i<=s.length;i++){const ch=s[i]||" ";if(st<0&&!/\s/.test(ch))st=i;if("([{⟨".includes(ch))d++;if(")]}⟩".includes(ch))d--;if(d===0&&/\s/.test(ch)&&st>=0){a.push(s.slice(st,i));st=-1;}}return a;}
function clean(s){let o="",i=0,d=0;while(i<s.length){if(d){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else i++;continue;}if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}o+=s[i++];}if(d)throw Error("Unclosed comment");return o;}
const packet=JSON.parse(I.packetRaw),F=Object.fromEntries(Object.entries(packet.files).map(([p,v])=>[p,v.content])),c=JSON.parse(F["CONSTRUCTION.json"]),m=JSON.parse(F["ENDPOINTS.json"]),source=F[m.source.path],audit=F["ImportedAudit.lean.txt"],api=JSON.parse(F["API_LOOKUP.json"]),copies=JSON.parse(F["COPY_MANIFEST.json"]),filePins={};
ck("expected packet identity",eqp(P(I.packetRaw),I.expectedPacket));
for(const [p,d]of Object.entries(packet.files)){filePins[p]=P(d.content);ck("exact leaf "+p,eqp(filePins[p],d));}
ck("single full endpoint metadata",packet.full_endpoints===1&&m.endpoints.length===1&&m.endpoints[0]===c.module+"."+c.name&&packet.module===c.module);
ck("source pin",eqp(P(source),m.source));ck("audit pin",eqp(P(audit),m.audit));
eq("held original base2 packet",F["context/BaseTwo.SOURCE_PACKET.json"],I.baseTwoPacketRaw);
eq("held original base2 review",F["context/BaseTwoReview.json"],I.baseTwoReviewRaw);
ck("Root original guarded-pair source pin",eqp(P(F["context/GuardedPair.lean.txt"]),{bytes:18440,sha256:"b0cfc3c7589385d5ddefdd7d0be7fbe9b3f7045eb14f85562eddcf0e1bde648e",git_blob:"de9c5c49eab9ae5a2abe3aaa1ea304584db088d8"}));
ck("Root guarded-pair review pin",eqp(P(F["context/GuardedPairReview.json"]),{bytes:18361,sha256:"0b846413d3dd149e9eabfeb19093c2f2248f75b1bc24e50ff6f235af41de45c8",git_blob:"74d982f73aff915fd981cc79da0a6f58edbc9f98"}));
ck("held source-reviewed EightOne source",eqp(P(F["context/EightOne.lean.txt"]),{bytes:22742,sha256:"7724cfd27924fd96cacf3a44689bfc96df965d8697c76f1f2de810b44867f44b",git_blob:"9988a70944a1effc19bfdd7fc106a5dc019d2fdc"}));
eq("held source-reviewed U9-following source",F["context/NineFollowing.lean.txt"],I.nineFollowingSource);
const base=JSON.parse(I.baseTwoPacketRaw),BF=Object.fromEntries(Object.entries(base.files).map(([p,v])=>[p,v.content])),baseSource=BF["ElevenFiveFourMirroredBaseTwoIncoming.lean.txt"],baseAudit=BF["ImportedAudit.lean.txt"];
const incoming=decl(baseSource,"physical_base_two_incoming_rows"),pair=decl(F["context/GuardedPair.lean.txt"],"physical_eight_seventeen_nine_pair"),current=decl(source,c.name);
eq("exact incoming public supplier header",c.original_incoming_arguments,incoming.arguments);
eq("exact paired public supplier header",c.pair_arguments,pair.arguments);
eq("exact incoming supplier result",c.incoming_goal,incoming.goal);
eq("exact paired supplier result",c.pair_goal,pair.goal);
eq("API lookup incoming header",api.incoming_supplier.arguments,incoming.arguments);
eq("API lookup paired header",api.paired_supplier.arguments,pair.arguments);
eq("full unchanged incoming expanded result",c.expanded_incoming_goal,api.incoming_supplier.expanded_goal);
eq("source full result composition",c.goal,"    ("+c.incoming_goal+") ∧\n    ("+c.pair_goal+") ∧\n"+c.terminal_goal);
eq("expanded full result composition",c.expanded_goal,"    ("+c.expanded_incoming_goal+") ∧\n    ("+c.pair_goal+") ∧\n"+c.terminal_goal);
eq("extracted full public header",current.arguments,c.arguments);
eq("extracted full public result",current.goal,c.goal);
const expectedHeader=incoming.arguments.replace("(hRoom : k+1<A)","(hRoom : k+2<A)").replace("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)","(hUNine : u (k+1)=9)");
eq("only room and first-U9 public specialization",c.arguments,expectedHeader);
const aa=binders(c.arguments);
ck("all31 actual arguments; no free carry parameters",aa.length===31&&aa.map(x=>x.name).join(" ")==="a e u A E L k ha he hu hEA hLE hag heg hae heu hRoom hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine");
ck("explicit first U9 and two-column room retained",c.arguments.includes("(hUNine : u (k+1)=9)")&&c.arguments.includes("(hRoom : k+2<A)"));
ck("no public second U9/Q9 assumption",!c.arguments.includes("u (k+2)=9")&&!c.arguments.includes("(hQ9 :"));
const expectedSource=c.imports.map(x=>"import "+x+"\n").join("")+"\n"+c.comment+"\nnamespace "+c.module+"\n"+c.opens+c.copied_helpers+c.new_helpers+"theorem "+c.name+"\n"+c.arguments+" :\n"+c.goal+" := by\n"+c.proof+"\n#print axioms "+c.module+"."+c.name+"\nend "+c.module+"\n";
eq("complete independent source rendering",source,expectedSource);
const example="example\n"+c.arguments+" :\n"+c.expanded_goal+" := by\n  exact "+c.module+"."+c.name+" "+aa.map(x=>x.name).join(" ")+"\n";
eq("complete full1 example",m.type_examples[0],example);
eq("audit renderer",audit,m.audit_header+example+"\n#print axioms "+c.module+"."+c.name+"\n");
eq("runtime trimmed audit renderer",audit,m.audit_header+m.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n#print axioms "+c.module+"."+c.name+"\n");
const baseExample=baseAudit.slice(baseAudit.indexOf("example\n")),bx=top(baseExample," := by\n"),bc=top(baseExample.slice(0,bx)," :\n");
eq("expanded incoming audit bound to actual original example",c.expanded_incoming_goal,baseExample.slice(bc+3,bx));
ck("expanded audit removes both custom predicates",!/\b(?:MirroredInletFourRows|BaseTwoIncomingCases)\b/.test(c.expanded_goal));
const copyNames=copies.entries.map(e=>e.name);ck("twelve exact helper names",copyNames.length===12&&JSON.stringify(copyNames)===JSON.stringify(c.copied_helper_names));
const helperPins={};for(const e of copies.entries){const h=F["copied/"+e.name+".lean.txt"];helperPins[e.name]=P(h);ck("exact literal helper "+e.name,eqp(P(h),e)&&F[e.origin.path].includes(h));}
eq("whole copied helper block",c.copied_helpers,copyNames.map(n=>F["copied/"+n+".lean.txt"]).join(""));
eq("new two-lemma arithmetic block",c.new_helpers,F["new/TERMINAL_ARITHMETIC.lean.txt"]);
ck("new helper statements are exact isolated Nat consequences",c.new_helpers.includes("(hBack : 0=(a+inner)/10)\n    (hBalance : a+10=17+10*low) :\n    a=7 ∧ low=0")&&c.new_helpers.includes("(hE : e=8+offset)\n    (hBalance : a+back+8=e+10*low) :\n    a+back=offset+10*low"));
const body=clean(c.proof),ps=body.indexOf("ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair"),pe=body.indexOf("\n  have hQFirst",ps),is=body.indexOf("ElevenFiveFourMirroredBaseTwoIncoming.physical_base_two_incoming_rows"),ie=body.indexOf("\n  refine ⟨hIncoming",is);
const pargs=args(body.slice(ps+"ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair".length,pe)),iargs=args(body.slice(is+"ElevenFiveFourMirroredBaseTwoIncoming.physical_base_two_incoming_rows".length,ie));
const pexpect="e u E L k he hu hLE heg heu hqE hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine".split(" ");
const iexpect="a e u A E L k ha he hu hEA hLE hag heg hae heu hpA hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQFirst".split(" ");
ck("exact23 paired supplier call",JSON.stringify(pargs)===JSON.stringify(pexpect)&&binders(pair.arguments).length===23);
ck("exact31 incoming supplier call",JSON.stringify(iargs)===JSON.stringify(iexpect)&&binders(incoming.arguments).length===31);
ck("both complete supplier conclusions retained",body.includes("refine ⟨hIncoming,hPair,?_⟩"));
ck("actual Q9 comes from paired first point",body.includes("hPair.1.2.2.2.1"));
ck("all room derives from original A/E bound",body.includes("pair_room_a A E k hEA hRoom"));
ck("all five terminal coefficient and carry bounds actual",["ha.2.2.1 q hqA","carry_bounded a A ha.2.2.1 (A-p)","carry_bounded a A ha.2.2.1 (A-q)","carry_bounded a A ha.2.2.1 (A-(q+1))","carry_bounded a A ha.2.2.1 (q+1)"].every(x=>body.includes(x)));
ck("same physical A growth balance",body.includes("incoming_column_balance a e A E p ha hEA hag hae hqA"));
ck("incoming case projection exact ten right projections",body.includes("hIncoming.2.2.2.2.2.2.2.2.2.2"));
ck("second complete pair and E cover kept",body.includes("have hSecondCopy := hPair.2.2")&&body.includes("hECover : e q=8 ∨ e q=17"));
ck("first-U9 rejects only displayed12/13/14 arms",["nine_not_other (u p) hUNine (Or.inl hTwelve.1)","nine_not_other (u p) hUNine (Or.inr (Or.inl hThirteen.1))","nine_not_other (u p) hUNine (Or.inr (Or.inr hFourteen.1))"].every(x=>body.includes(x)));
ck("E1 branch normalizes q index before rewriting",body.includes("change nextColumns a A q+10*carry a (A-p)=\n      output a q+a p+carry a (A-q) at hGrowth"));
ck("E1 A9/back0 actual growth lower bound",body.includes("rw [hAPBackZero,hAPOne,hAQBackZero] at hGrowthSmall")&&body.includes("low_nine_previous_bound (e q) (output a q) hGrowthSmall"));
ck("E1 forces E17 using preserved cover",body.includes("next_e_large (e q) hLower hECover"));
ck("E1 actual zero back equation has correct orientation",body.includes("hAQBackZero.symm.trans hBackQ"));
ck("E1 low1/back0 mismatch retained",body.includes("rw [hAPLowOne,hAPOne,hAPBackZero,hAQBackZero,hTerminalEq] at hMismatch"));
ck("E1 terminal equation uses definitionally equal constant additions",body.includes("have hTerminalBalance : a q+10=17+10*carry a (q+1) := hMismatch"));
ck("terminal A7 does not add room or carry hypotheses",body.includes("terminal_seven_from_zero_back\n      (a q) (carry a (A-(q+1))) (carry a (q+1)) hBackZero hTerminalBalance"));
ck("E1 old alpha1 and actual gamma0 retained",body.includes("hAOldBackOne,hAQBackZero,hTerminalEq"));
ck("E10 exact regular base8 physical data reused",body.includes("regular_incoming_data a e A E p 8 ha hEA hag hae\n      hqA hAPTen hALowTen"));
ck("E10 actual quotient recurrences passed to both old scalar cases",body.includes("hAQ hPreviousBound hInnerBound hActualBack hActualLow hZeroBalance")&&body.includes("hAQ hPreviousBound hInnerBound hActualBack hActualLow hNineBalance"));
const zeroStart=body.indexOf("have hZeroBalance := cancel_eight_balance"),zeroEnd=body.indexOf("have hZero := zero_base_cases",zeroStart),zeroRegion=body.slice(zeroStart,zeroEnd);
ck("zero-offset result explicitly normalized before application",zeroRegion.includes("rw [Nat.zero_add] at hZeroBalance"),{actual_type:"a+back=0+10*low",required_type:"a+back=10*low",native_diagnostic:false});
ck("E17 branch preserves nonzero nine-offset exactly",body.includes("carry a (q+1)) 9 hSeventeen.1 hShiftedAtQ"));
ck("no broad public omega or public case enumeration",!/\b(?:omega|interval_cases|native_decide|decide)\b/.test(body));
const terminal=noLets(c.terminal_goal),tf=split(terminal,"∧"),branches=split(tf.slice(6).join("∧"),"∨");
ck("terminal first-level six facts plus case disjunction",tf.length===7);
ck("two first E families retained",branches.length===2);
const one=split(branches[0],"∧"),ten=split(branches[1],"∧"),four=split(ten[5],"∨");
ck("E1 has13 correlated facts",one.length===13);
ck("E10 has five prefix facts plus four alternatives",ten.length===6&&four.length===4);
const nt=s=>s.replace(/\s+/g,"");
const expectedOne=["e p=1","carry e (E-p)=0","carry e q=0","a p=9","beta=0","carry a q=1","alpha=1","gamma=0","e q=17","carry e (E-q)=1","carry e (q+1)=1","a q=7","low=0"];
ck("exact E1 terminal fields",JSON.stringify(one.map(nt))===JSON.stringify(expectedOne.map(nt)));
const expectedFour=[
["e q=8","carry e (E-q)=0","carry e (q+1)=0","a q=0","gamma=0","low=0"],
["e q=8","carry e (E-q)=0","carry e (q+1)=0","a q=9","gamma=1","low=1","beta=1","delta=1"],
["e q=17","carry e (E-q)=1","carry e (q+1)=1","a q=18","gamma=1","low=1"],
["e q=17","carry e (E-q)=1","carry e (q+1)=1","a q=9","gamma=0","low=0","beta=0","delta=0"]];
for(let j=0;j<4;j++)ck("exact E10 terminal family "+(j+1),JSON.stringify(split(four[j],"∧").map(nt))===JSON.stringify(expectedFour[j].map(nt)));
const sc=clean(source);
ck("source syntax guard",!/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|run_tac|run_cmd)\b/.test(sc));
ck("exact source imports and unchanged limits",sc.split("\n").filter(s=>s.startsWith("import ")).join("\n")===c.imports.map(s=>"import "+s).join("\n")&&sc.includes("set_option maxHeartbeats 4000000")&&sc.includes("set_option maxRecDepth 100000"));
ck("full1 axiom query and imported example once",(audit.match(/^example$/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1);
ck("no additional future-room assertion",!c.terminal_goal.includes("q+1<A"));
if(I.originalPacketRaw){
 const oldPacket=JSON.parse(I.originalPacketRaw),oldFiles=Object.fromEntries(Object.entries(oldPacket.files).map(([k,v])=>[k,v.content])),oldSource=oldFiles["ElevenFiveFourMirroredBaseTwoReturn.lean.txt"],oldC=JSON.parse(oldFiles["CONSTRUCTION.json"]),line="      rw [Nat.zero_add] at hZeroBalance\n";
 eq("complete original packet preserved",F["history/ORIGINAL_SOURCE_PACKET.json"],I.originalPacketRaw);
 ck("one exact 40-byte normalization insertion",source.split(line).length===2&&P(line).bytes===40&&P(source).bytes-P(oldSource).bytes===40);
 eq("source inverse to original",source.replace(line,""),oldSource);
 eq("public proof inverse to original",c.proof.replace(line,""),oldC.proof);
 eq("original complete public arguments",c.arguments,oldC.arguments);
 eq("original complete public result",c.goal,oldC.goal);
 eq("original expanded public result",c.expanded_goal,oldC.expanded_goal);
 eq("original full1 audit unchanged",audit,oldFiles["ImportedAudit.lean.txt"]);
 eq("original twelve copied helpers unchanged",c.copied_helpers,oldC.copied_helpers);
 eq("original two new private helper bodies unchanged",c.new_helpers,oldC.new_helpers);
 ck("R1 no native result asserted",packet.status.startsWith("SOURCE_ONLY")&&m.status==="SOURCE_ONLY");
}
return {schema:"p196-independent-guarded-base-two-source-checks-v1",all_checks_pass:C.every(x=>x.pass),check_count:C.length,checks:C,module:c.module,endpoints:m.endpoints,packet:P(I.packetRaw),source:P(source),audit:P(audit),metadata:P(F["ENDPOINTS.json"]),arguments:aa,call_maps:{paired:binders(pair.arguments).map((b,i)=>({...b,actual:pargs[i]})),incoming:binders(incoming.arguments).map((b,i)=>({...b,actual:iargs[i]}))},retained_types:{incoming:P(c.incoming_goal),expanded_incoming:P(c.expanded_incoming_goal),pair:P(c.pair_goal)},terminal:P(c.terminal_goal),proof:P(c.proof),helper_pins:helperPins,new_helpers:P(c.new_helpers),file_pins:filePins};
}