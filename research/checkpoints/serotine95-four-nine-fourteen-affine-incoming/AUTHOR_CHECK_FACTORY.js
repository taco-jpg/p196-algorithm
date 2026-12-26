function verifyFourNineFourteen(I,U,G){
 const P=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}
function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

 const s=I.source,a=I.audit,ds=declarations(s),pub=ds.filter(x=>!x.private),fqn=I.endpoint,ar=a.slice(a.indexOf("example")+7,a.indexOf(":="));
 const checks=[],ok=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 ok("full1",pub.length===1&&I.module+"."+pub[0].name===fqn);
 ok("full_audit_trim_type",pub[0].raw_type.trim()===ar.trim());
 ok("full15_argument_order",JSON.stringify(binderNames(pub[0].raw_type))===JSON.stringify(["k","W","b","f","v","d","hk","hcanon","hW","hb","hf","hv","h0","h1","h2"]));
 ok("exact_audit_application",a.includes("exact "+fqn+" k W b f v d hk hcanon hW hb hf hv h0 h1 h2"));
 ok("only_foundation_import",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ok("audit_import_only_target",a.match(/^import .+$/gm).join("\n")==="import "+I.module);
 ok("no_placeholders",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 ok("no_lint_suppression",!/set_option\s+linter\.[^\n]*false/.test(s));
 ok("17_declarations",ds.length===17);
 for(const n of I.structural_names){const x=ds.find(y=>y.name===n).text;ok("donor_c87_"+n,x===I.c87_structural[n]);ok("accepted_b974_"+n,x===I.accepted_b974_structural[n]);}
 for(const [n,t]of Object.entries(I.head_helpers))ok("native_pending_head_donor_"+n,ds.find(x=>x.name===n).text===t);
 for(const n of["nongrowing_affine_second","nongrowing_affine_third","growing_affine_second","growing_affine_third"]){const x=ds.find(y=>y.name===n).text;ok("explicit_conjunction_"+n,x.indexOf("refine ⟨")>0&&x.indexOf("refine ⟨")<x.indexOf("simp only"));ok("finite_bit_splits_"+n,x.includes("with rfl | rfl <;>"));}
 for(const x of["Canonical (orbit 196 (k-1)) a L","Admissible L (columnSum a L) ∧ 4 ≤ L","(∀ i : Nat, i < W →","carry (columnSum a L) L = 0 ∧ L = W","carry (columnSum a L) L = 1 ∧ L+1 = W ∧ b = 0","[2,4+3*b,5+10*(1-b)+v]","[0,0,0,1-b]","[0,0,1-b,(1-b)*f*v]","[13,5+9*e,5+2*v+f*v+9*h]","[0,1,e,h]","[1,e,h,r]"])ok("public_"+x,pub[0].raw_type.includes(x));
 ok("actual_witnesses_returned",s.includes("refine ⟨a,L,hprev,ha,hL,hwidth,hcols,?_⟩"));
 ok("width4_both_cases",I.public_proof.includes("rcases hbCases with rfl | rfl"));
 ok("source_full_print_inside_namespace",s.includes("#print axioms "+fqn)&&s.indexOf("#print axioms")<s.lastIndexOf("\nend "));
 ok("audit_full_print",a.includes("#print axioms "+fqn));
 return{schema:"p196-four-nine-fourteen-source-author-checks-v1",status:"SOURCE_AUTHOR_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,native_actions:0,original_endpoint_requests:0,old_census_reruns:0,new_diagnostic_reruns:0,source_pin:P(s),audit_pin:P(a),full_type_pin:P(pub[0].raw_type.trim()),raw_public_type:pub[0].raw_type,raw_audit_type:ar,raw_type_equal:pub[0].raw_type===ar,argument_order:binderNames(pub[0].raw_type)};
}
