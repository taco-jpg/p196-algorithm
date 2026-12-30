function review(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,project,spine};")(),checks=[];
function ok(name,value,detail){if(!value)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(x,name){const p=pin(x.raw);ok("whole-pin-"+name,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
for(const[k,x]of Object.entries(I.selected))vp(x,k);for(const[k,x]of Object.entries(I.old))vp(x,"old-"+k);vp(I.author_builder,"author-builder-not-executed");vp(I.author_input,"author-input-not-executed");vp(I.next_ports.source,"next-source");vp(I.next_ports.review,"next-review");vp(I.foundation,"foundation");
const s=I.selected.source.raw,a=I.selected.audit.raw,o=I.old.source.raw,oa=I.old.audit.raw,D=JSON.parse(I.selected.delta.raw),M=JSON.parse(I.selected.metadata.raw),AI=JSON.parse(I.author_input.raw);
ok("author-input-old-source",AI.source===o&&AI.audit===oa);
ok("old754-binding",AI.old_independent_reproduction===I.old.independent.pin.git_blob&&JSON.stringify(AI.old_review)==="[754,18]");
let rebuilt=o;for(const [i,c]of D.changes.entries()){ok("unique-delta-old-"+i,rebuilt.split(c.old).length===2);rebuilt=rebuilt.replace(c.old,c.new);}ok("whole-forward-source-delta",rebuilt===s);
let inv=s;for(let i=D.changes.length-1;i>=0;i--){const c=D.changes[i];if(c.new){ok("unique-delta-new-"+i,inv.split(c.new).length===2);inv=inv.replace(c.new,c.old);}else{ok("unique-removed-helper-anchor",inv.split(c.anchor).length===2);inv=inv.replace(c.anchor,c.old+c.anchor);}}ok("whole-inverse-source-delta",inv===o);
ok("only-five-disclosed-source-spans",D.changes.length===5);
ok("whole-audit-single-row-deletion",oa.replace(D.audit_removed_row,"")===a&&oa.split(D.audit_removed_row).length===2);
function block(src,name,priv=true){const mark=(priv?"private theorem ":"theorem ")+name,start=src.indexOf(mark);if(start<0)throw Error("missing "+name);const rest=src.slice(start),at=rest.slice(mark.length).search(/\n(?:private theorem |theorem |#print axioms |end )/);return at<0?rest:rest.slice(0,mark.length+at);}
for(const n of I.expected.unchanged_privates)ok("literal-private-"+n,block(s,n).trimEnd()===block(o,n).trimEnd());
ok("removed-unused-helper",o.includes("private theorem narrow_next_two_zero_back")&&!s.includes("narrow_next_two_zero_back"));
ok("public-name-set",JSON.stringify(s.match(/^theorem .*$/gm))===JSON.stringify(I.expected.publics.map(n=>"theorem "+n)));
const publics=I.expected.publics.map(n=>P.decl(s,"theorem "+n)),oldPublics=I.expected.publics.map(n=>P.decl(o,"theorem "+n));
for(let i=0;i<publics.length;i++){const x=publics[i],y=oldPublics[i];ok("public-arity-"+i,x.names.length===I.expected.arities[i]);ok("literal-domain-"+i,x.domain===y.domain);ok("metadata-argument-list-"+i,JSON.stringify(M.endpoints[i].arguments)===JSON.stringify(x.names));ok("metadata-full-header-"+i,M.endpoints[i].header.trim()===x.header);ok("metadata-result-"+i,M.endpoints[i].return_type===x.result);}
ok("full24-proof-literal",publics[0].body===oldPublics[0].body);
ok("full32-header-literal",publics[1].header===oldPublics[1].header);
const ex1=P.decl(a,"example"),ex2=P.decl(a,"example",a.indexOf("\nexample",a.indexOf("example")+1)+1),oldEx2At=oa.indexOf("\nexample",oa.indexOf("example")+1),newEx2At=a.indexOf("\nexample",a.indexOf("example")+1);
ok("full32-audit-suffix-literal",a.slice(newEx2At)===oa.slice(oldEx2At));
for(let i=0;i<2;i++){const ex=[ex1,ex2][i],d=publics[i];ok("audit-domain-"+i,P.compact(ex.domain)===P.compact(d.domain));ok("audit-result-"+i,P.compact(ex.result)===P.compact(d.result));ok("fully-applied-audit-"+i,ex.body.trim()==="by\n  exact P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement."+I.expected.publics[i]+" "+d.names.join(" "));}
const oldN=P.decl(block(o,"narrow_six_seven_eight_profiles"),"private theorem narrow_six_seven_eight_profiles"),newN=P.decl(block(s,"narrow_six_seven_eight_profiles"),"private theorem narrow_six_seven_eight_profiles");
ok("scalar-domain-literal",oldN.domain===newN.domain);
function ors(n){const r=[];while(n.kind==="or"){r.push(n.left);n=n.right;}r.push(n);return r;}
for(const [label,before,after]of [["scalar",oldN.result,newN.result],["public24",oldPublics[0].result,publics[0].result]]){
const bs=P.spine(P.prop(before)),as=P.spine(P.prop(after));ok(label+"-common-four-fields",bs.length===5&&as.length===5&&bs.slice(0,4).every((v,i)=>P.compact(v.raw)===P.compact(as[i].raw)));
const br=ors(bs[4]),ar=ors(as[4]);ok(label+"-exact-three-retained-rows",br.length===4&&ar.length===3&&[0,1,3].every((j,i)=>P.compact(br[j].raw)===P.compact(ar[i].raw)));
ok(label+"-removed-row-Bnine-bnzero",/b(?: i)?=9/.test(br[2].raw)&&/bn=0|carry b \(i\+1\)=0/.test(br[2].raw));
}
const helper=P.decl(block(s,"narrow_high_small_last_carry"),"private theorem narrow_high_small_last_carry");
const expectedDomain="(b f bn bb : Nat) (_hB : b≤18) (_hBB : bb≤1) (_hLowLower : 10*bn≤b) (_hBackLower : 10≤b+bb) (_hF : f≤8) (_hMap : f+10*(bn+1)=2*b+bb)";
ok("new-helper-complete-domain",P.compact(helper.domain)===P.compact(expectedDomain)&&P.compact(helper.result)==="bn=1");
ok("new-helper-ordinary-linear-proof",helper.body==="by\n  omega");
const hB=newN.groups.find(g=>g.names[0]==="_hB"),ht=P.prop(hB.type),expectedProjection=[[[1],"b≤18"],[[2,1],"bb≤1"],[[2,2,1],"10*bn≤b"],[[2,2,2,2,1],"10≤b+bb"]];
for(const[path,wanted]of expectedProjection)ok("helper-actual-B-projection-"+path.join("."),P.compact(P.project(ht,path).raw)===P.compact(wanted));
ok("helper-application-literal",newN.body.includes("have hBn := narrow_high_small_last_carry b f bn bb\n    _hB.1 _hB.2.1 _hB.2.2.1 _hB.2.2.2.2.1 hFBound _hBMap"));
ok("F-bound-from-three-cases",newN.body.includes("have hFBound : f≤8 := by\n    rcases _hF with hSix | hSeven | hEight <;> omega"));
ok("three-final-cases",newN.body.endsWith("rcases _hF with hSix | hSeven | hEight <;> omega"));
const valid=[];let examined=0;
for(let b=0;b<=18;b++)for(let f=0;f<=8;f++)for(let bn=0;bn<=1;bn++)for(let bb=0;bb<=1;bb++){examined++;if(10*bn<=b&&10<=b+bb&&f+10*(bn+1)===2*b+bb){valid.push({b,f,bn,bb});ok("new-four-Nat-helper-state-"+valid.length,bn===1,{b,f,bn,bb});}}
ok("complete-helper-bound-reduction",examined===684&&valid.length===9,{reason:"All naturals b/f/bb are explicitly bounded by18/8/1; 10*bn<=b<=18 implies bn<=1."});
const contradictionCertificate={bn_ge_two:"10*bn<=b<=18 implies bn<=1.",bn_zero:["f+10=2*b+bb and b+bb>=10 imply f>=b.","f<=8 implies b<=8.","b+bb>=10 and bb<=1 imply b>=9.","The last two bounds contradict."]};
ok("both-reflected-B-values-preserved",new Set(valid.map(v=>v.bb)).size===2);
const old32body=oldPublics[1].body,new32body=publics[1].body,cutOld=old32body.indexOf("  have hKNext"),cutNew=new32body.indexOf("  have hRows");
ok("old-M18-nextK8-proof-literal",cutOld>0&&cutNew>0&&old32body.slice(0,cutOld).replace("  have hNextL : i+1<N+1 := Nat.lt_trans hRoom (Nat.lt_succ_self N)\\n","")===new32body.slice(0,cutNew));
ok("direct-three-row-projection",new32body.includes("have hRows := hBase.2.2.2.2"));
ok("redundant-NoBad-eliminated",!new32body.includes("hNoBad")&&!new32body.includes("hKNext")&&!new32body.includes("hJNext"));
ok("same-final-back-carry-and-constructor",new32body.slice(new32body.indexOf("  have hKBack"))===old32body.slice(old32body.indexOf("  have hKBack")));
const rows=ors(P.spine(P.prop(publics[0].result))[4]);for(let i=0;i<3;i++)ok("K-reflected-next-projection-"+i,P.compact(P.project(rows[i],[2,2,2,2,2,1]).raw)==="backCarrykL(i+1)=1");
ok("full32-strict-room-literal",publics[1].groups.some(g=>g.names[0]==="hRoom"&&P.compact(g.type)==="i+1<N"));
ok("full32-interior-M-map-literal",publics[1].groups.some(g=>g.names[0]==="hMK"&&P.compact(g.type)==="∀r,r<N→nextColumnsmNr=kr"));
ok("no-extra-actual-premise",publics.every(d=>!/(?:orbit|Canonical|Palindrome|FullProfiledRun)/.test(d.domain)));
const NP=P.decl(I.next_ports.source.raw,"theorem low_one_three_high_small_profiles");
ok("existing23-source-call-domain",NP.names.length===23&&JSON.stringify(NP.names)===JSON.stringify(publics[0].names.slice(0,23)));
ok("existing23-whole-call-retained",publics[0].body.includes("OneFiveTwoNextPorts.low_one_three_high_small_profiles "+NP.names.join(" ")));
ok("existing23-profile-projection",publics[0].body.includes("· exact hProfiles.2"));
ok("unchanged-import",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(o.match(/^import .*$/gm)));
ok("no-placeholders-native-or-lint-bypass",!/(?:\bsorry\b|\badmit\b|native_decide|by_contra|set_option linter|set_option warningAsError false)/.test(s+a));
ok("no-realizability-claim",s.includes("no realizability is claimed"));
const findings=["The exact five-span forward and inverse source delta is reproduced without executing the author builder.","The first24 caller domain and whole proof body remain literal; only the redundant disjunct is removed from its type.","The full32 header and expanded audit suffix are byte-identical to the previously reviewed source.","Seven other private declarations remain wholly literal; one obsolete private contradiction helper is removed.","The new four-Nat lemma uses both the actual reflected-B lower bound and the unchanged nongrowing balance.","Every projected premise in the helper application is checked against the complete conjunction type.","Natural-number bounds reduce the new helper to a complete684-assignment check; all nine feasible assignments have bn=1.","A separate symbolic inequality certificate excludes bn=0 and bn>=2 for all natural inputs.","The former badF8 row has bn=0 and is excluded locally, without the older M argument.","The three retained correlated rows are identical to the corresponding previously reviewed rows; no realizability is asserted.","The retained M18/nextK>=8 proof is literal after deletion of an unused local width alias; its direct row/back-carry projection is checked.","The existing NextPorts23 contract is reused with its exact selected source and separate153/1395 review authority.","Prior754/18 mathematics and all old suites, data producers and author programs are not replayed.","This is independent source/API/delta validation; native compilation and actual24 integration remain separate."];
return{schema:"p196-independent-six-eight-sharpen-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,selected:{source:I.selected.source.pin,audit:I.selected.audit.pin},check_results:checks,findings_detail:findings,new_helper:{finite_assignments_examined:examined,feasible:valid,symbolic_certificate:contradictionCertificate},reused:{old754:I.old.independent.pin,next153:I.next_ports.review.pin,executed:false},limits:I.scope,source_corrections:0,reviewer_corrections:2,native:0};
}