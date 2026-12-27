function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
const B=I.build_input,O=I.outputs,old=P.decl(B.parent.source.raw,"actual_seventh_ten_eleven_correlated_guards"),d=P.decl(O.source.raw,B.endpoint),a=P.decl(O.audit.raw,"full_type");
for(const[n,f]of Object.entries(O))ok("pin-"+n,JSON.stringify(pin(f.raw))===JSON.stringify(f.pin),f.pin);
ok("eight-original-callers",JSON.stringify(d.names)===JSON.stringify(old.names)&&d.names.length===8,d.names);
ok("literal-original-domain",P.compact(d.domain)===P.compact(old.domain),d.domain);
ok("whole-parent-result",d.result.startsWith("("+old.result+") ∧"),pin(old.result));
ok("new-result-assembly",P.compact(d.result)===P.compact(B.result),d.result);
ok("literal-audit-domain",P.compact(d.domain)===P.compact(a.domain),a.domain);
ok("literal-audit-result",P.compact(d.result)===P.compact(a.result),a.result);
ok("audit-all-eight",a.body.includes(B.endpoint+" t W f ht hf hRoom hPrefix hExit"),a.body);
ok("whole-proof",P.compact(d.body)===P.compact(B.proof),pin(d.body));
ok("old-call-all-eight",d.body.includes("t W f ht hf hRoom hPrefix hExit"),B.prior_peer);
ok("canonical-admissibility",B.foundation.raw.includes("theorem canonical_admissible")&&d.body.includes("NormalizationBridge.canonical_admissible"),"same f/W/time");
ok("reflection-field",B.foundation.raw.includes("(∀ i, i < L → q i = q (L - 1 - i))")&&d.body.includes("hAdm.2.2.2.1 0"),"W=9 contradicts F0=18,F8=17");
const fields=P.spine(P.prop(old.result.slice(old.result.indexOf("(iterPairs (columnSum f W) W 6).1"))));
ok("parent-has-twelve-fields",fields.length===12,fields.length);
ok("guard-projection",JSON.stringify(fields[10]).includes("DoubleLowGuard")&&d.body.includes("(hOld hPal).2.2.2.2.2.2.2.2.2.2.1"),fields[10]);
for(const j of [6,7,8])ok("same-guard-"+j,d.body.includes("(hGuards "+j+" (by omega))"),j);
ok("physical-call",d.body.includes("(columnSum f W) W hAdm hRoom10 hPrefix8 hEight hSmall"),B.physical.source.pin);
ok("no-new-caller-width",d.domain.includes("9≤W")&&!d.domain.includes("10≤W"),d.domain);
ok("only-conclusion-hypotheses",!d.domain.includes("hPal")&&!d.domain.includes("hTen")&&!d.domain.includes("hEight"),B.extra);
ok("ordinary-source",!/(sorry|admit|native_decide|by_contra)/.test(O.source.raw),"no native");
for(const [id,text]of Object.entries({same:"SAME canonical supplied F and same iterPairs7; no new witness.",domain:"Whole prior full8 caller domain is byte-retained.",parent:"Complete old conclusion remains the first conjunct.",room:"Width10 is derived by width9 reflection, using only retained F0 and conditional F8.",guards:"The retained all-index actual S guard supplies6/7/8 under the same palindrome.",small:"Natural-order contradiction converts F9<=3 impossibility into4<=F9.",physical:"New physical full7 remains source-only with its own author report.",old:"Prior independent1332+23 is reused without replay.",native:"No compiler, host, original, ref, or old census was used.",scope:"Only F7=10/F8=17 is sharpened; all other original cases survive."}))findings.push({id,text});
return{schema:"p196-actual-adapter-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,native:0};}
