function declarations(s){
 const matches=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],result={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=s.slice(m.index,i+1<matches.length?matches[i+1].index:undefined);const end=body.search(/\n(?:end |#print axioms )/);if(end>=0)body=body.slice(0,end);const doc=body.lastIndexOf("\n/--");if(doc>=0)body=body.slice(0,doc);result[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:body.trimEnd()};}
 return result;
}
function rawType(d){const p=d.body.indexOf(":= by");if(p<0)throw Error("No theorem proof "+d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,p);}
function explicitArgs(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Unexpected binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);x=x.split("\n#print ")[0];const p=x.indexOf(":= by");return{raw:x.slice(7,p),call:x.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkReview(I,H){
 const G={common:[],obstruction:[],selector:[]},C=(g,n,v)=>G[g].push({name:n,pass:v===true}),stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(a,b)=>stable(a)===stable(b),E=(g,n,a,b)=>C(g,n,eq(a,b)),J=k=>JSON.parse(I.bodies[k]),has=(g,n,t,parts)=>C(g,n,parts.every(p=>t.includes(p))),occ=(s,x)=>s.split(x).length-1;
 for(const [k,r] of Object.entries(I.references))E("common","whole reference "+k,H(I.bodies[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 E("common","whole reference cardinality",Object.keys(I.references).length,I.whole_reference_count);
 E("common","whole reference byte total",Object.values(I.references).reduce((a,x)=>a+x.bytes,0),I.whole_reference_bytes);
 E("common","current actual commit",J("current-core-meta").sha,I.source_commit);
 E("common","actual original/audit commit",J("original-core-meta").sha,I.audit_commit);
 E("common","current sole parent",J("current-core-meta").parents.map(x=>x.sha),[I.audit_commit]);
 const tree=J("current-source-tree"),beforeTree=J("original-source-tree");
 C("common","complete current source tree",tree.truncated===false&&tree.tree.length===4);
 C("common","original source tree complete",beforeTree.truncated===false&&beforeTree.tree.length===4);
 const cd=J("current-directory"),od=J("original-directory");
 for(const n of ["PROVENANCE.json","MATHEMATICS.md","CHECKPOINT.json"])E("common","unchanged current document "+n,cd.find(x=>x.name===n).sha,od.find(x=>x.name===n).sha);
 const prov=J("provenance"),repair=J("source-repair"),api=J("current-api"),oldApi=J("original-api");
 E("common","two modules four endpoints",[api.module_count,api.endpoint_count,api.modules.length],[2,4,2]);
 E("common","uncompiled author scope",api.status,"SOURCE_ONLY_UNCOMPILED");E("common","no native acceptance",api.native_acceptance,false);
 E("common","repair recorded original core",repair.prior_core,I.audit_commit);E("common","two proof changes one metadata change",repair.changes.length,3);
 E("common","all operations bounded",Object.values(I.operations),Array(Object.keys(I.operations).length).fill(0));
 const f=J("accepted-union").providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");E("common","accepted Foundation whole identity",{bytes:f.source.bytes,sha256:f.source.sha256,git_blob:f.source.git_blob},H(I.bodies.foundation));
 has("common","actual admission contract preserved",I.bodies["current-admission-contract"],['STANDARD = "p196-independent-source-api-review-v1"','SOURCE_API_PASS_NATIVE_PENDING','type(reviewed["explicit_imported_types"]) is int','"source_origin_commit"','"audit_origin_commit"']);
 const pg=J("parent-genuine"),pds=declarations(I.bodies["parent-source"]),pa=auditExamples(I.bodies["parent-audit"]);
 E("common","independent parent report actual commit",J("parent-genuine-meta").sha,I.parent.genuine_commit);
 E("common","parent receipt actual sole ancestry",J("parent-genuine-final").parents.map(x=>x.sha),[I.parent.genuine_commit]);
 E("common","independent parent genuine status",pg.status,"SOURCE_API_PASS_NATIVE_PENDING");
 E("common","independent parent exact source",pg.source_origin_commit,I.parent.source_commit);
 E("common","independent parent exact source identity",{bytes:pg.source.bytes,sha256:pg.source.sha256,git_blob:pg.source.git_blob},H(I.bodies["parent-source"]));
 E("common","independent parent exact audit identity",{bytes:pg.audit.bytes,sha256:pg.audit.sha256,git_blob:pg.audit.git_blob},H(I.bodies["parent-audit"]));
 E("common","parent native status remains pending",pg.native_acceptance,false);
 E("common","parent mathematics attribution",pg.checks_passed,170);
 C("common","parent authorship disclosure",I.parent.source_authored_by_current_reviewer===true&&I.parent.whole_genuine_author==="/root/native117_retry");
 for(const [i,g] of I.module_keys.entries()){
  const m=I.modules[g],s=I.bodies[g+"-source"],a=I.bodies[g+"-audit"],old=I.bodies[g+"-before"],ds=declarations(s),os=declarations(old),xs=auditExamples(a),mp=api.modules[i],op=oldApi.modules[i];
  E(g,"complete source pin",H(s),{bytes:m.source.bytes,sha256:m.source.sha256,git_blob:m.source.git_blob});E(g,"complete audit pin",H(a),{bytes:m.audit.bytes,sha256:m.audit.sha256,git_blob:m.audit.git_blob});
  for(const role of ["source","audit"]){const name=m[role].path.split("/").pop(),leaf=tree.tree.find(x=>x.path===name);E(g,"actual current "+role+" leaf",[leaf.sha,leaf.size],[H(I.bodies[g+"-"+role]).git_blob,H(I.bodies[g+"-"+role]).bytes]);}
  E(g,"original audit literal leaf",beforeTree.tree.find(x=>x.path===m.audit.path.split("/").pop()).sha,m.audit.git_blob);
  E(g,"actual imports",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),m.imports);
  E(g,"audit single exact import",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[m.module]);
  E(g,"exact public endpoint order",Object.values(ds).filter(x=>!x.private).map(x=>m.module+"."+x.name),m.endpoints);
  E(g,"full imported example count",xs.length,m.endpoints.length);
  E(g,"source print endpoint order",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),m.endpoints);
  E(g,"audit print endpoint order",[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),m.endpoints);
  for(const z of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){C(g,"source strict option "+z,s.includes(z));C(g,"audit strict option "+z,a.includes(z));}
  C(g,"no admitted/unsupported proof form",!/^\s*(?:sorry|admit|axiom|unsafe)\b|\b(?:by_contra|native_decide|norm_num)\b/m.test(s));
  C(g,"no strictness/linter suppression",!/set_option\s+(?:linter|warningAsError|autoImplicit\s+true)|\bset_option\s+maxHeartbeats\s+0\b/.test(s));
  C(g,"source namespace closes",s.includes("namespace "+m.module)&&s.includes("end "+m.module));
  E(g,"declaration headers unchanged",Object.values(ds).map(x=>x.body.split(":=")[0]),Object.values(os).map(x=>x.body.split(":=")[0]));
  const fix=repair.changes[i];E(g,"repair exact file",fix.file,m.source.path.slice(I.source_prefix.length+1));
  E(g,"single forward frame occurrence",occ(old,fix.before),1);E(g,"single inverse frame occurrence",occ(s,fix.after),1);
  E(g,"full forward source reconstruction",old.replace(fix.before,fix.after),s);E(g,"full inverse source reconstruction",s.replace(fix.after,fix.before),old);
  E(g,"declared before pin",H(old),fix.before_source);E(g,"declared after pin",H(s),fix.after_source);
  for(const [j,e] of m.endpoints.entries()){
   const n=e.split(".").pop(),r=rawType(ds[n]),ar=xs[j].raw;
   E(g,"original literal public type "+n,r,rawType(os[n]));E(g,"complete raw audit type "+n,ar,r);
   E(g,"published raw source map "+n,mp.raw_public_types[e],r);E(g,"published raw audit map "+n,mp.raw_expanded_types[e],ar);
   E(g,"original API literal type "+n,op.raw_public_types[e],r);
   E(g,"full source map "+n,m.full_public_types[e],r.trim());E(g,"full audit map "+n,m.full_expanded_types[e],ar.trim());
   E(g,"independent source arguments "+n,explicitArgs(r),m.argument_order[e]);
   E(g,"published argument order "+n,mp.argument_order[e],m.argument_order[e]);
   E(g,"published caller count "+n,mp.explicit_argument_counts[e],m.argument_order[e].length);
   E(g,"whole explicit audit caller "+n,xs[j].call,e+" "+m.argument_order[e].join(" "));
  }
 }
 const ds=declarations(I.bodies["obstruction-source"]),don=declarations(I.bodies.donor);
 E("obstruction","declaration partition",[Object.keys(ds).length,Object.values(ds).filter(x=>x.private).length],[16,13]);
 E("obstruction","eleven literal helpers",prov.literal_private_helpers.length,11);
 for(const x of prov.literal_private_helpers){E("obstruction","whole donor body "+x.name,ds[x.name].body,don[x.name].body);const sep=x.name==="actual_positive_clock"||x.name==="high_transition"?3:2;E("obstruction","literal donor span pin "+x.name,H(ds[x.name].body+"\n".repeat(sep)),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});}
 E("obstruction","complete donor origin",H(I.bodies.donor),{bytes:prov.private_helper_donor.bytes,sha256:prov.private_helper_donor.sha256,git_blob:prov.private_helper_donor.git_blob});
 E("obstruction","single accepted import",I.modules.obstruction.imports,["P196.Foundations.LychrelDigitSums"]);
 C("obstruction","no third-sixteen public caller",!I.bodies["obstruction-source"].includes("TenThreeSixteenNineIncoming"));
 const phys=ds.no_admissible_into_ten_three_twelve_zero.body;
 has("obstruction","both physical growth cases",phys,["by_cases hng : carry p L = 0","have hg : carry p L = 1 := by omega","carry_bounded p L ha.2.2.1 L"]);
 has("obstruction","first exact NG cell",phys,["ng_cell p L 0 0 0 10","ng_zero_zero _ 10","hng rfl hh0 h0"]);
 has("obstruction","second exact NG cell",phys,["ng_cell p L 1 0 0 3","ng_zero_zero _ 3","hng hl1 hh1' h1"]);
 has("obstruction","third exact NG cell",phys,["ng_cell p L 2 0 1 12","p 2 = 16 ∧ carry p 3 = 1 ∧ carry p (L-3) = 0"]);
 has("obstruction","fourth exact NG cell",phys,["ng_cell p L 3 1 0 0","hng hl3 hh3 h3"]);
 has("obstruction","G head shared ports",phys,["growing_head p L 10","p 0 = 9","carry p 1 = 0","carry p (L-1) = 1"]);
 has("obstruction","G second quotient and carry",phys,["high_transition p L 1","p 1 = 13","carry p 2 = 1","folded_carry_transition p L 1"]);
 has("obstruction","G actual third inputs",phys,["growing_ten_three_twelve_third (p 2)","(carry p (L-2)) (carry p (L-3))","(high_transition p L 2 ha (by omega)) he2.symm"]);
 has("obstruction","same positive contribution",phys,["0 < (p 2+carry p (L-3))%10","affine_eight_positive_residue (carry p (L-2))","(p 3+carry p 3)%10+(p 2+carry p (L-3))%10","rw [h3] at he3"]);
 has("obstruction","scalar complete input bounds",ds.growing_ten_three_twelve_third.body,["x ≤ 18","b ≤ 1","c ≤ 1","b = (x+c)/10","(x+1)%10+(13+b)%10 = 12","x = 8+9*b"]);
 has("obstruction","scalar direct binary binders",ds.growing_ten_three_twelve_third.body,["hbCases : b = 0 ∨ b = 1","hcCases : c = 0 ∨ c = 1","rcases hbCases with rfl | rfl"]);
 has("obstruction","positive residue exact bits",ds.affine_eight_positive_residue.body,["(b c : Nat)","0 < (8+9*b+c)%10","rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl <;> decide"]);
 const act=ds.actual196_ten_three_twelve_zero_impossible.body;
 has("obstruction","actual exact predecessor",act,["actual_positive_clock k W d hcanon hW","actual_predecessor k W d hk hcanon hW","no_admissible_into_ten_three_twelve_zero (columnSum p L) L ha hL"]);
 for(let j=0;j<4;j++)C("obstruction","same actual column join "+j,act.includes("((hjoin "+j+" (by omega)).trans h"+j+")"));
 has("obstruction","canonical bridge exact clock width",ds.actual_predecessor.body,["Canonical (orbit 196 (k-1)) a L","Admissible L (columnSum a L) ∧ 4 ≤ L","nextWidth (columnSum a L) L = W","decimalLength_of_canonical","same_canonical_columns"]);
 has("obstruction","physical bound no extra history hypothesis",rawType(ds.no_admissible_into_ten_three_twelve_zero),["(_hL : 4 ≤ L)","(h3 : nextColumns p L 3 = 0)"]);
 const bit=ds.actual196_ten_three_affine_bits_equal.body;
 has("obstruction","corrected exact equality split",bit,["by_cases heq : c = e","· exact heq","have hc1 : c = 1","have he0 : e = 0","exact False.elim"]);
 has("obstruction","offdiagonal actual call",bit,["(hec : e ≤ c)","columnSum d W 2 = 12","columnSum d W 3 = 0","actual196_ten_three_twelve_zero_impossible k W d hcanon hW h0 h1 hd2 hd3"]);
 E("obstruction","three complete raw sizes",I.modules.obstruction.endpoints.map(e=>H(I.modules.obstruction.raw_public_types[e]).bytes),[209,223,282]);
 E("obstruction","three complete caller counts",I.modules.obstruction.endpoints.map(e=>I.modules.obstruction.explicit_argument_counts[e]),[8,9,14]);
 const sd=declarations(I.bodies["selector-source"]),sn=I.modules.selector.endpoints[0].split(".").pop(),sel=sd[sn].body,ty=J("type-extension"),pr=rawType(pds[I.parent.endpoint.split(".").pop()]),sr=rawType(sd[sn]);
 E("selector","single complete public declaration",Object.keys(sd),[sn]);E("selector","same parent raw type",ty.parent_raw_type,pr);
 E("selector","actual complete selected type",ty.selected_raw_type,sr);E("selector","whole forward type extension",pr+ty.addition,sr);
 E("selector","exact inverse type extension",sr.slice(0,sr.length-ty.addition.length),pr);
 E("selector","raw byte sizes",[H(pr).bytes,H(ty.addition).bytes,H(sr).bytes],[1230,23,1253]);
 E("selector","parent raw genuine match",pg.raw_public_types[I.parent.endpoint],pr);
 E("selector","parent raw imported match",pa[1].raw,pr);
 E("selector","parent exact source path",ty.parent_path,I.parent.source_path);E("selector","parent exact source origin",ty.parent_commit,I.parent.source_commit);
 E("selector","two exact imports",I.modules.selector.imports,["P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming","P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction"]);
 E("selector","single parent call",occ(sel,I.parent.endpoint),1);
 has("selector","unchanged original caller",sel,["k W d hcanon hW h0 h1 h2 h3 hhigh4"]);
 has("selector","same retained witness tuple",sel,["hW10,hk13,hk,hstrict,p,L,hcanP,ha,hL,hplus,hg,hnext,hjoin","b,c,e,f,hb,hc,he,hf,hec,hef,hpre,hlow,hhigh,hfit8"]);
 has("selector","single-tactic same-list second column",sel,["have hp := hpre","simp only [List.cons.injEq,and_true] at hp","simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hp.2.1"]);
 has("selector","same-clock actual obstruction use",sel,["(k-1) L c e p hcanP (by omega) hc he hec hp.1 hp1 hp.2.2.1 hp.2.2.2"]);
 has("selector","only guarded equality appended",sel,["have hselect : b = 0 → c = e","intro hb0","hlow,hhigh,hfit8,hselect"]);
 for(const frag of ["10 ≤ W ∧ 13 ≤ k","0 < k ∧ (k-1) < k","Canonical (orbit 196 (k-1)) p L","9 ≤ L ∧ L+1 = W","nextWidth (columnSum p L) L = W","∀ i : Nat, i < W → nextColumns","e ≤ c ∧ e ≤ f","[0,1,b,c,e]","[1,b,c,e,f]","(L = 8 → f = e)"])C("selector","retained field "+frag,sr.includes(frag)&&pr.includes(frag));
 E("selector","one complete caller count",I.modules.selector.explicit_argument_counts[I.modules.selector.endpoints[0]],10);
 const results={};for(const [g,xs] of Object.entries(G)){const failed=xs.filter(x=>!x.pass);results[g]={checks_passed:xs.length-failed.length,checks_failed:failed.length,checks:xs,failures:failed.map(x=>x.name)};}
 const all=Object.values(G).flat(),bad=all.filter(x=>!x.pass);return{schema:"p196-ten-three-obstruction-diagonal-independent-checks-v1",results,checks_passed:all.length-bad.length,checks_failed:bad.length,failures:bad.map(x=>x.name),native_execution:false};
}
