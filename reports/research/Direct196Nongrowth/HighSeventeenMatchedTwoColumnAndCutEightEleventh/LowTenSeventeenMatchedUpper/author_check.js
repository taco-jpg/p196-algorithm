function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,spine};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
function block(s,m){const p=s.indexOf(m),z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
const B=I.build_input,O=I.outputs,old=P.decl(B.parent.source.raw,"low_matched_eighth_following_restrictions"),d=P.decl(O.source.raw,B.endpoint),a=P.decl(O.audit.raw,"full_type");
for(const[n,f]of Object.entries(O))ok("pin-"+n,JSON.stringify(pin(f.raw))===JSON.stringify(f.pin),f.pin);
ok("exact28-domain",P.compact(d.domain)===P.compact(old.domain)&&d.names.length===28,d.names);
ok("whole-old-result",d.result.startsWith("("+old.result+") ∧"),pin(old.result));
ok("source-proof",P.compact(d.body)===P.compact(B.proof),pin(d.body));
ok("audit-domain",P.compact(d.domain)===P.compact(a.domain),a.domain);
ok("audit-result",P.compact(d.result)===P.compact(a.result),a.result);
ok("audit-all28",a.body.includes(d.names.join(" ")),d.names);
for(const n of B.helper_names)ok("literal-helper-"+n,block(O.source.raw,"private theorem "+n)===block(B.parent.source.raw,"private theorem "+n),n);
const fields=P.spine(P.prop(old.result));ok("old-nine-fields",fields.length===9,fields.length);
ok("ten-projection",JSON.stringify(fields[6]).includes("f 7=10")&&d.body.includes("hOld.2.2.2.2.2.2.1 hTen"),fields[6]);
ok("both-reflected-projection",JSON.stringify(fields[8]).includes("backCarry k")&&d.body.includes("hOld.2.2.2.2.2.2.2.2 hBoth.1 hBoth.2"),fields[8]);
for(const q of ["k","j","c","b"])ok("actual-equation-"+q,d.body.includes("nongrowing_balance "+q+" (N+1) 8")&&d.body.includes("carry "+q+" 9=("+q+" 8+carry "+q+" 8)/10"),q);
ok("ordinary-source",!/(sorry|admit|native_decide|by_contra)/.test(O.source.raw),"no native");
ok("saved-data-pin",pin(I.saved_raw).git_blob==="39b7b6f7ba6513b3bb4428a76b4d902e45a89787",pin(I.saved_raw));
const data=JSON.parse(I.saved_raw);for(let i=0;i<data.profiles.length;i++){const v=data.profiles[i].one;ok("existing-witness-"+i,v.e.f7!==10||v.e.f8!==17||(v.e.K8.bn===1&&v.e.J8.bn===1&&v.f9<=3),{profile:data.profiles[i].profile,f9:v.f9});}
const local=[];for(let mask=0;mask<16;mask++){const [bk,bj,bc,bb]=Array.from({length:4},(_,i)=>(mask>>i)&1);const k=5,j=2*k+bk,c=2*j+1+bj-20,b=2*c+bc,f=2*b+1+bb-10*Math.floor((b+1)/10);const admissibleBack=Math.floor((c+bc)/10)===0&&Math.floor((b+bb)/10)===0;const row={mask,bk,bj,bc,bb,k,j,c,b,f,admissibleBack};local.push(row);ok("fixed-eighth-balance-"+mask,!admissibleBack||f!==17||(bk===1&&bj===1),row);}
for(const text of ["Whole old28 domain/result retained.","Only same reflected ninth correlations are added.","Actual8 balances, not a table, prove the implication.","Existing old both-reflected conclusion supplies F9<=3.","All old F11/corner arms remain in the retained parent.","Old DATA records were read; no producer was rerun.","The new16 fixed-column substitutions are supplemental arithmetic checks.","Source-only parent is not promoted to native acceptance.","The actual canonical adapter independently gives the opposite F9 lower bound under Pal.","No host/native/original/ref action."])findings.push({text});
return{status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,local,source:O.source.pin,audit:O.audit.pin,native:0};}
