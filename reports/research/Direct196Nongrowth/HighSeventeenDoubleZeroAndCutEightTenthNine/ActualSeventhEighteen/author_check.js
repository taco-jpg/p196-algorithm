function review(I){
const B=I.build,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,prop,spine,compact,project,trimComments};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[],findings=[];
function ck(name,yes){if(!yes)throw Error("CHECK_FAILED "+name);checks.push({name,pass:true});}
function eq(n,a,b){ck(n,a===b);}
function same(n,a,b){eq(n,P.compact(a),P.compact(b));}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
function lay(d){let n=P.prop(d.result);if(n.kind==="forall")n=n.body;let e=n.right;while(e.kind==="arrow")e=e.right;ck("SAME outer exists",e.kind==="exists");const fields=P.spine(e.body);let st=fields.at(-1);while(st.kind==="arrow")st=st.right;ck("SAME stop exists",st.kind==="exists");const sf=P.spine(st.body);return{whole:n,exists:e,fields,stop:st,stopFields:sf,pal:sf.at(-1)};}
for(const [key,v]of Object.entries(I.outputs))for(const k of ["bytes","sha256","git_blob"])eq(key+" "+k,pin(v.raw)[k],v.pin[k]);
for(const [key,v]of [["parent",B.parent.source],["parent audit",B.parent.audit],["new31",B.supplier.source],["new31 audit",B.supplier.audit],["donor",B.donor.source],["donor audit",B.donor.audit],["Foundation",B.foundation],["old31",B.old_ports]])for(const k of ["bytes","sha256","git_blob"])eq(key+" "+k,pin(v.raw)[k],v.pin[k]);
const s=I.outputs.source.raw,a=I.outputs.audit.raw,d=P.decl(s,"theorem "+B.endpoint),pd=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),ad=P.decl(a,"example"),pad=P.decl(B.parent.audit.raw,"example");
eq("arity24",d.names.length,24);eq("all caller names",JSON.stringify(d.names),JSON.stringify(pd.names));eq("literal domain",d.domain,pd.domain);
eq("whole header inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal),pd.header);
const oldFq=B.parent.module+"."+B.parent.endpoint,newFq=B.module+"."+B.endpoint;
eq("whole audit inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newFq).join(oldFq).replace(B.auditNewPal,B.auditOldPal),B.parent.audit.raw);
const L=lay(d),PL=lay(pd),AL=lay(ad),PAL=lay(pad);
for(const [tag,x,y]of [["source",L,PL],["audit",AL,PAL]]){eq(tag+" witness names",x.exists.binders,y.exists.binders);eq(tag+" stop",x.stop.binders,y.stop.binders);eq(tag+" outer count",x.fields.length,y.fields.length);eq(tag+" stop count",x.stopFields.length,y.stopFields.length);for(let i=0;i<x.fields.length-1;i++)eq(tag+" outer field"+i,x.fields[i].raw,y.fields[i].raw);for(let i=0;i<x.stopFields.length-1;i++)eq(tag+" stop field"+i,x.stopFields[i].raw,y.stopFields[i].raw);eq(tag+" palindrome guard",x.pal.left.raw,y.pal.left.raw);same(tag+" entire old result",x.pal.right.left.raw,y.pal.right.raw);same(tag+" appended result",x.pal.right.right.raw,B.extra);}
same("two parent projections to reviewed0f0",PL.pal.right.left.left.raw,I.old0f0Pal);
eq("five literal helpers",B.helper_names.length,5);
for(const n of B.helper_names){const b=block(s,"private theorem "+n);eq("literal helper "+n,b,block(B.donor.source.raw,"private theorem "+n));ck("local visible helper "+n,s.indexOf(b)<d.start);}
ck("exact supplied whole proof",s.includes(d.header+" := "+B.proof));
eq("same canonical frame",B.fragments.canonical_frame,B.donor.canonical_frame);ck("same frame used",d.body.includes(B.donor.canonical_frame.trim()));
const swapped=B.donor.ports_fragment.replace("GroupThreeCutEightMatchedFollowing.matched_seven_eight_following_ports","GroupThreeMatchedSevenFollowingEighteen.matched_seven_forces_following_eighteen");
eq("only qualified supplier changed",B.fragments.ports,swapped);ck("full31 argument fragment used",d.body.includes(swapped.trim()));
for(const text of ["have hWhole := hCut hPal\n  refine ⟨hWhole,?_⟩","have hExisting := hWhole.1.1","intro hAtEight hF8Ten hF9Seven","have hStrong := hPorts.2 hF9Seven"])ck("proof "+text,d.body.includes(text));
ck("no added caller frame",!d.domain.includes("FullProfiledRun")&&!d.domain.includes("hPal"));
ck("same24 parent call",d.body.includes(B.parent.module.replace("P196.Direct196Nongrowth.","")+"."+B.parent.endpoint+"\n      "+d.names.join(" ")));
const sd=P.decl(B.supplier.source.raw,"theorem "+B.supplier.endpoint),old31=P.decl(B.old_ports.raw,"theorem matched_seven_eight_following_ports");
eq("supplier arity31",sd.names.length,31);same("old31 domain",sd.domain,old31.domain);const sp=P.prop(sd.result);same("whole old31 conclusion",sp.left.raw,old31.result);ck("new7 guard",sp.right.kind==="arrow");same("exact7 guard",sp.right.left.raw,"f i=7");
const gf=P.spine(sp.right.right);eq("generic fields8",gf.length,8);
let ext=P.prop(B.extra);for(const g of ["matchedStop=8","columnSum f U 8=10","columnSum f U 9=7"]){same("guard "+g,ext.left.raw,g);ext=ext.right;}
const fields=P.spine(ext);eq("actual fields8",fields.length,8);
const actual=["columnSum c C 10=9","columnSum b B 10=9","columnSum f U 10=18","carry (columnSum c C) 11=0","carry (columnSum b B) 11=0","backCarry (columnSum j J) (N+1) 11=0","backCarry (columnSum c C) (N+1) 11=1","backCarry (columnSum b B) (N+1) 11=0"];
const generic=["c(i+1)=9","b(i+1)=9","f(i+1)=18","carry c(i+2)=0","carry b(i+2)=0","backCarry j(N+1)(i+2)=0","backCarry c(N+1)(i+2)=1","backCarry b(N+1)(i+2)=0"];
for(let i=0;i<8;i++){same("generic field"+i,gf[i].raw,generic[i]);same("actual field"+i,fields[i].raw,actual[i]);}
const typed=d.body.slice(d.body.indexOf("  change columnSum c C 10=9")+9,d.body.indexOf(" at hStrong"));same("typed normalized result",typed,ext.raw);ck("exact conclusion",d.body.endsWith("exact hStrong"));
const meta=JSON.parse(I.outputs.metadata.raw),ledger=JSON.parse(I.outputs.ledger.raw);
eq("metadata arity",meta.endpoints[0].arity,24);eq("metadata complete type",meta.endpoints[0].complete_type,"∀ "+d.domain+", "+d.result);eq("metadata full audit",meta.endpoints[0].expanded_audit_type,ad.result);eq("31 caller slots",ledger.full31_map.length,31);for(const[i,n]of sd.names.entries())ck("bound supplier slot "+n,Boolean(ledger.full31_map[i]));
eq("parent import",s.split("import "+B.parent.module+"\n").length-1,1);eq("new31 import",s.split("import "+B.supplier.module+"\n").length-1,1);
for(const bad of [/\bsorry\b/,/\badmit\b/,/\baxiom\s+/,/\bnative_decide\b/,/\bby_contra\b/,/set_option\s+maxHeartbeats\s+0/])ck("no shortcut "+bad,!bad.test(P.trimComments(s)));
eq("same source settings",s.slice(s.indexOf("set_option autoImplicit"),s.indexOf("namespace "+B.module)).trim(),B.settings);
eq("source only status",meta.status,"SOURCE_ONLY_UNCOMPILED");eq("parent265 reused",B.parent.review.checks,265);eq("old31 and donor846 reused",B.donor.review.checks,846);
eq("new31 review remains pending",B.supplier.status,"AUTHOR_FROZEN_INDEPENDENT_REVIEW_PENDING_NATIVE_PENDING");
for(const key of ["builder","input"])ck(key+" genuinely saved before author",I.receipts[key].created&&I.receipts[key].whole_readback);
findings.push(
"Complete original24 callers and whole541ff parent retained.",
"SAME eight actual witnesses and matchedStop retained.",
"Existing Palindrome/stop8/F8=10/F9=7 guards stay conclusion-side.",
"High17/M7=3 and both older M8 alternatives remain unchanged.",
"Reviewed846 canonical map/time/width fragment reused literally.",
"Only the qualified supplier changes in the31-argument call.",
"New31 retains its entire old result and supplies eight exact fields.",
"C10=B10=9,F10=18; low C/B11=0; reflected J/C/B11=0/1/0.",
"Explicit typed change normalizes indices10/11.",
"Old F10=0 or18 text stays historical; the new equality excludes0.",
"No new caller, selected frame, tail or actual witness.",
"New31 scalar delta remains separately peer/native pending.",
"Lower10/11 candidate is preserved separately, not imported.",
"Prepublication comment-count correction did not alter proof/type/audit.",
"No native, host, original intake, census or ref action.");
return{schema:"p196-actual-small-ninth-eighteen-author-review-v1",status:"PASS_SOURCE_AUTHOR_CHECKS_NATIVE_PENDING",counts:{checks:checks.length,findings:findings.length},checks,findings,pins:Object.fromEntries(Object.entries(I.outputs).map(([k,v])=>[k,v.pin])),reused_authorities:{parent:B.parent.review,old31_and_maps:B.donor.review,new31_status:B.supplier.status},history:I.history,native:0};
}
return review;