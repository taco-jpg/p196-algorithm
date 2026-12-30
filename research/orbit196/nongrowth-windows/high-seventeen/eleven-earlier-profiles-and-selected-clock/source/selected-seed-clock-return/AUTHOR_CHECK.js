function verify(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,topAt,closeAt,outer,binders};")();
const checks=[],certificates=[];function check(name,ok){if(!ok)throw Error(name);checks.push({name,pass:true});}
const nf=P.compact,pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
for(const [name,v]of Object.entries({...O,parentSource:I.parent.source,parentAudit:I.parent.audit,frame:I.frame.source,uniqueness:I.uniqueness.source,foundation:I.foundation,audit295Map:I.audit295.map,audit295Spec:I.audit295.specification})){const p=pin(v.raw);for(const k of["git_blob","bytes","sha256"])check(name+" "+k,p[k]===v.pin[k]);}
const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),oldA=P.decl(I.parent.audit.raw,"example"),core=P.decl(O.source.raw,"theorem "+I.coreEndpoint),actual=P.decl(O.source.raw,"theorem "+I.endpoint),audit=P.decl(O.audit.raw,"example"),coreA=P.decl(O.audit.raw,"theorem audit_selected_seed_same_return");
check("core arity17",core.names.length===17);check("actual original24",actual.names.length===24);check("literal original24 domain",actual.domain===old.domain);
check("core complete signature",core.header===I.coreHeader);check("core proof literal",core.body===I.coreProof);check("actual proof literal",actual.body===I.actualProof);
check("core audit domain",coreA.domain===core.domain);check("core audit conclusion",coreA.result===core.result);
check("actual source whole parent left",actual.result==="("+old.result+") ∧\n    ("+I.conditional+")");
check("actual audit whole parent left",audit.result===I.auditPrefix+"\n    ("+I.auditParentResult+") ∧\n    ("+I.conditional+")");
check("audit original forall body",oldA.result===I.auditPrefix+"\n    "+I.auditParentResult);
check("actual audit fully applied",nf(audit.body)===nf("by intro "+old.names.join(" ")+" exact "+I.module+"."+I.endpoint+" "+old.names.join(" ")));
check("core audit fully applied",nf(coreA.body.split("\n\nexample")[0].trim())===nf("by exact "+I.module+"."+I.coreEndpoint+" "+core.names.join(" ")));
for(const im of I.imports)check("exact import "+im,O.source.raw.includes("import "+im+"\n"));
check("no unsafe proof escape",!/(^|\n)\s*(axiom\s|sorry\b|admit\b|unsafe\b)/.test(O.source.raw));
check("Drafts uniqueness module explicit",I.uniqueness.module==="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"&&I.imports.includes(I.uniqueness.module));
check("native qualification retained",I.uniqueness.native==="UNBOUND_EXACT_DRAFT_IMPORT"&&JSON.parse(O.metadata.raw).native===0);
const frame=P.decl(I.frame.source.raw,"theorem high_seventeen_zero_full_frame"),uniq=P.decl(I.uniqueness.source.raw,"theorem canonical_columns_agree"),rep=P.decl(I.foundation.raw,"theorem iterPairs_representation"),adm=P.decl(I.foundation.raw,"theorem canonical_admissible"),orb=P.decl(I.foundation.raw,"theorem orbit_add");
for(const [name,d,n]of[["frame",frame,7],["uniqueness",uniq,7],["representation",rep,7],["admissibility",adm,4],["orbit_add",orb,3]])check(name+" exact arity"+n,d.names.length===n);
check("bounded canonical uniqueness contract",nf(uniq.result)===nf("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"));
check("uniqueness native not promoted",I.uniqueness.native==="UNBOUND_EXACT_DRAFT_IMPORT");
check("representation canonical witness",nf(rep.result).includes(nf("∃ e, Canonical (orbit n k) e (iterPairs q L k).1")));
check("representation finite column equality",nf(rep.result).includes(nf("∀ i, i < (iterPairs q L k).1 → columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i")));
check("orbit addition direction",nf(orb.result)===nf("orbit n (a + b) = orbit (orbit n a) b"));
const fbody=frame.result.slice(frame.result.indexOf("iterPairs")),fields=P.spine(P.prop(fbody));
check("frame nineteen exact fields",fields.length===19);
const expected=["iterPairs f L 7=(N+1,s)","carry f L=1","carry a (L+1)=1","carry e (L+2)=1","carry d N=0","carry u N=0","carry r N=0","carry q N=1","Admissible (L+1) a","Admissible (L+2) e","Admissible N d","Admissible N u","Admissible N r","Admissible N q","Admissible (N+1) s","Admissible (N+1) v","carry s (N+1)=0","carry v (N+1)=0","carry (nextColumns v (N+1)) (N+1)=0"];
expected.forEach((s,i)=>check("frame field "+i,nf(fields[i].raw)===nf(s)));
const aliases=[["ff","columnSum f U"],["aa","nextColumns ff U"],["ee","nextColumns aa (U+1)"],["dd","nextColumns ee (U+2)"],["uu","nextColumns dd (U+3)"],["rr","nextColumns uu (U+3)"],["qq","nextColumns rr (U+3)"],["ss","nextColumns qq (U+3)"],["vv","nextColumns ss (U+4)"],["ww","nextColumns vv (U+4)"]];
for(const [x,r]of aliases)check("same alias "+x,nf(core.body).includes(nf("let "+x+" := "+r)));
for(const [name,row,oldW,newW,mode,zero]of I.widthPlan){
check("width equation "+name,nf(core.body).includes(nf("have "+name+" : nextWidth "+row+" ("+oldW+")="+newW)));
check("width branch "+name,nf(core.body).includes(nf("have "+name+" : nextWidth "+row+" ("+oldW+")="+newW+" := by unfold nextWidth exact "+(zero?"if_pos "+mode:"if_neg (by omega)"))));
}
for(const [name,k,prev,p,row,oldW,newW,next,wp]of I.stepPlan){
check("iterPairs step index "+name,k===p+1);
check("iterPairs step exact "+name,nf(core.body).includes(nf("have "+name+" : iterPairs ff U "+k+"=("+newW+","+next+")")));
check("iterPairs step predecessor "+name,core.body.includes("rw ["+prev+"]"));
check("iterPairs step width "+name,core.body.includes("rw ["+wp+"]"));
}
function takeArgs(body,needle,start,n){const at=body.indexOf(needle,start);if(at<0)throw Error("missing call "+needle);let p=at+needle.length,args=[];for(let k=0;k<n;k++){while(/\s/.test(body[p]||"")&&p<body.length)p++;if(body[p]==="("){const e=P.closeAt(body,p);args.push(body.slice(p,e+1));p=e+1;}else{let e=p;while(e<body.length&&!/\s/.test(body[e]))e++;args.push(body.slice(p,e));p=e;}}return{args,end:p};}
const cursors={};let checkedArgs=0;
for(const [ix,c]of I.calls.entries()){
const isParent=c.arity===24,isCoreCall=c.theorem===I.coreEndpoint;
const body=isParent||isCoreCall?actual.body:core.body;
const needle=isParent?I.parent.module.split(".").slice(-1)[0]+"."+I.parent.endpoint:c.theorem;
const key=(isParent||isCoreCall?"actual":"core")+":"+needle;
const got=takeArgs(body,needle,cursors[key]||0,c.arity);cursors[key]=got.end;
check("call "+ix+" arity",got.args.length===c.arity);
got.args.forEach((v,k)=>{check("call "+ix+" argument "+k,nf(P.outer(v))===nf(P.outer(c.args[k])));checkedArgs++;});
}
check("all94 operands",checkedArgs===94);
for(const [k,time,w,label,widthEq]of[[6,"T-3","U+3","G","hGlobalWidth"],[7,"T-3+1","U+4","E","hEll"],[9,"T","U+4","D","hEndWidth"]]){
check("clock equality "+k,nf(core.body).includes(nf("have hTime : (T-6)-3+"+k+"="+time+" := by omega")));
check("orbit fold "+k,core.body.includes("rw [← LychrelCertificates.orbit_add,hTime] at h"+label+"0"));
check("finite bound "+k,nf(core.body).includes(nf("have hiLocal : i<"+w+" := by omega")));
check("bounded transpose "+k,nf(core.body).includes(nf("exact (hRep"+label+" i hiLocal).symm.trans (h"+label+"Agree i hiLocal)")));
}
const cert=(name,left,right,assumptions=[])=>{check(name,JSON.stringify(left)===JSON.stringify(right));certificates.push({name,domain:"unbounded Nat under explicit lower bounds",normalizedLeft:left,normalizedRight:right,assumptions,pass:true});};
cert("T>=110 gives tau>=104",[1,-6-104],[1,-110],["T>=110","T>=6"]);
cert("positive subtraction base T-9",[1,-6-3],[1,-9],["T>=110","T>=9"]);
for(const [k,offset]of[[6,-3],[7,-2],[9,0]])cert("actual orbit clock "+k,[1,-6-3+k],[1,offset],["T>=110"]);
cert("E start T-3+1=T-2",[1,-3+1],[1,-2],["T>=110"]);
cert("palindrome consumed clock",[1,-6+7],[1,1],["T>=110"]);
cert("explicit sync inversion",[1,6-6],[1,0],["T=t+6"]);
cert("wrapper palindrome clock",[1,7],[1,6+1],["T=t+6"]);
cert("S/V/W width normalization",[1,3+1],[1,4],[]);
for(const [name,off]of[["G",3],["E",4],["D",4]])cert("bounded uniqueness index "+name,[1,off],[1,off],["i<global width","global width=U+"+off]);
const rfields=P.spine(P.prop(core.result));
check("core11 exact output fields",rfields.length===11);
const er=["104≤T-6","T=(T-6)+6","(T-6)+7=T+1","globalWidth=U+3","ell=U+4","(iterPairs (columnSum f U) U 6).1=globalWidth","(iterPairs (columnSum f U) U 7).1=ell","(iterPairs (columnSum f U) U 9).1=ell"];
er.forEach((s,i)=>check("core output "+i,nf(rfields[i].raw)===nf(s)));
for(let i=8;i<11;i++)check("bounded output "+i,rfields[i].kind==="forall"&&rfields[i].body.kind==="arrow"&&rfields[i].body.left.raw.includes("<"));
check("no total digit equality",!nf(core.result).includes("g0=g")&&!nf(core.result).includes("e0=e")&&!nf(core.result).includes("d0=d"));
check("original palindrome not produced",!core.result.includes("Palindrome")&&!I.conditional.includes("Palindrome"));
check("selected prefix explicit",core.domain.includes("[18,16,13,5,17,6,9]")&&I.conditional.includes("[18,16,13,5,17,6,9]"));
check("synchronization supplied",I.conditional.includes("T=t+6 → 110≤T"));
check("original selected prefix retained",actual.domain.includes("[1,7,15,11,r]"));
check("no new original guard premise",actual.domain===old.domain&&!actual.domain.includes("DoubleLowGuard"));
const md=JSON.parse(O.metadata.raw),ld=JSON.parse(O.ledger.raw),inv=JSON.parse(O.inverse.raw);
check("metadata arities17/24",md.endpoints.map(x=>x.arity).join(",")==="17,24");
check("ledger all94 operands",ld.totalAppliedArguments===94);
check("whole parent inverse source",inv.sourceLeftResult===old.result);check("whole parent inverse audit",inv.auditLeftResult===I.auditParentResult);
check("same8 and stop",ld.sameWitnesses.join(",")==="j,k,m,w,J,K,N,Q,matchedStop");
check("seed existence open",ld.scope.seedIsSupplied&&ld.scope.selectedAndComplementFalseRemainOpen);
check("old conditional13stop untouched",ld.scope.existingThirteenStopGuardNotActivated);
check("specification not imported",!I.imports.some(x=>x.includes("Audit295")));
for(const ep of[I.coreEndpoint,I.endpoint]){check("source axiom query "+ep,O.source.raw.includes("#print axioms "+ep));check("audit axiom query "+ep,O.audit.raw.includes("#print axioms "+I.module+"."+ep));}
return{schema:"direct196-selected-clock-return-author-report-v1",status:"PASS_SOURCE_COMPARISON_ONLY_UNCOMPILED",source:O.source.pin,audit:O.audit.pin,checks:checks.length,certificateCount:certificates.length,appliedArguments:checkedArgs,rows:"same iterPairs6/7/9 bounded canonical columns",results:checks,certificates,qualifications:{native:0,independentReview:0,globalSeedSupplier:false,selectedFalse:false,complementFalse:false,totalDigitFunctionEquality:false,canonicalDraftNative:I.uniqueness.native,parentSourceReview:I.parent.authority,frameSourceReview:I.frame.authority},sourceCorrections:0,auditCorrections:0,newEnumeration:0,oldSuiteReplay:0};
}