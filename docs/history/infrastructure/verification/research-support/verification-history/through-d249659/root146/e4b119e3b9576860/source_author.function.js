"use strict";
return function checkSelectedSource(B){
  const H=new Function(B.hash_helper)(),checks=[];
  const ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const norm=s=>s.replace(/\s+/g," ").trim(),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const S=B.source,A=B.audit,C=B.core_source,T=B.certificate;
  for(const [name,pin]of Object.entries(B.pins))ck("input:"+name,same(H.pin(B[name]),pin));
  const ns="Direct196Overflow.BFiveTwelveTenTwelveNineSelected";
  const publicName="actual_five_twelve_ten_twelve_nine_selected_history";
  const parentName="actual_five_twelve_ten_twelve_nine_growing_history";
  const defStart=S.indexOf("def FiveTwelveTenTwelveNineSelectedAt"),thmStart=S.indexOf("theorem "+publicName);
  const selectedDef=S.slice(defStart,thmStart).trimEnd();
  const oldDef=C.slice(C.indexOf("def FiveTwelveTenTwelveNineEarlierAt"),C.indexOf("theorem "+parentName)).trimEnd();
  const suffix=" ∧\n    a=1 ∧ b=1 ∧ c=1 ∧ r=1 ∧ k=1 ∧\n    wordPrefix (columnSum z R) 5=[14,16,12,18,9]";
  ck("predicate.exact_forward",selectedDef===oldDef.replace("def FiveTwelveTenTwelveNineEarlierAt","def FiveTwelveTenTwelveNineSelectedAt")+suffix);
  ck("predicate.exact_inverse",selectedDef.slice(0,-suffix.length).replace("def FiveTwelveTenTwelveNineSelectedAt","def FiveTwelveTenTwelveNineEarlierAt")===oldDef);
  const oldBody=oldDef.slice(oldDef.indexOf(":=")+2).trim(),body=selectedDef.slice(selectedDef.indexOf(":=")+2).trim();
  const mark="(R a b c r k : Nat),";
  const oldInner=oldBody.slice(oldBody.indexOf(mark)+mark.length).trim(),inner=body.slice(body.indexOf(mark)+mark.length).trim();
  function splitTop(s,separator){let depth=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([⟨".includes(s[i]))depth++;else if(")]⟩".includes(s[i]))depth--;else if(depth===0&&s[i]===separator){out.push(s.slice(last,i).trim());last=i+1;}}out.push(s.slice(last).trim());return out;}
  const oldFields=splitTop(oldInner,"∧"),fields=splitTop(inner,"∧");
  ck("predicate.count37_plus6",oldFields.length===37&&fields.length===43);
  for(let i=0;i<37;i++)ck("predicate.same_old_field:"+i,fields[i]===oldFields[i]);
  ck("predicate.selected_fields",same(fields.slice(37),["a=1","b=1","c=1","r=1","k=1","wordPrefix (columnSum z R) 5=[14,16,12,18,9]"]));
  ck("predicate.one_same_existential",(body.match(/∃/g)||[]).length===1&&body.includes("∃ (z : Nat → Nat) (R a b c r k : Nat),"));
  ck("predicate.audit_whole",A.includes("\n"+body+"\n  ) := rfl"));


  const header=S.slice(thmStart,S.indexOf(":= by",thmStart)).trim();
  const expected="theorem "+publicName+" (t L : Nat) (d : Nat → Nat) (room : 6≤L) (late : 24≤t) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=[5,12,10,12,9]) : FiveTwelveTenTwelveNineSelectedAt t L d";
  ck("theorem.complete_type",norm(header)===norm(expected));
  const ex=A.slice(A.indexOf("example"),A.indexOf(":=",A.indexOf("example"))).replace(/^example/,"theorem "+publicName).replaceAll("_root_."+ns+".","");
  ck("theorem.audit_type",norm(ex)===norm(header));
  ck("theorem.audit_application",A.includes("_root_."+ns+"."+publicName+"\n    t L d room late can head"));
  const endpts=[ns+"."+publicName,ns+".FiveTwelveTenTwelveNineSelectedAt"];
  ck("queries.two_exact",same([...S.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpts)&&same([...A.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpts));
  ck("imports.exact",same([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Direct196Overflow.BFiveTwelveTenTwelveNineReturn","P196.DigitCarry.TerminalNineGrowingCylinders"]));
  ck("source.no_proof_escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
  ck("source.no_layer_recomputation",!/\b(?:inverseLayerClosed|inverseLayersClosed|rootsInvClosed|growInvClosed)\b/.test(S));
  ck("source.no_forward_filter",!/\b(?:FwdW3|late_prefix_mem)\b/.test(S));
  ck("source.only_parent_history_call",(S.match(/\.actual_five_twelve_ten_twelve_nine_growing_history/g)||[]).length===1&&S.includes("t L d room can head"));
  ck("source.only_one_certificate_call",(S.match(/\.actual196_late_growing_prefix_unique/g)||[]).length===1&&S.includes("(t-1) R z (by omega) canZ"));
  ck("source.actual_own_clock",S.includes("(late : 24≤t)")&&T.includes("(ht : 23≤t) (he : Canonical (orbit 196 t) e J)"));
  ck("source.actual_shared_witness",S.includes("rcases history with ⟨sameCan,sameHead,wide,currentClock,z,R,a,b,c,r,k,")&&S.includes("exact ⟨sameCan,sameHead,wide,currentClock,z,R,a,b,c,r,k,"));
  ck("source.exact_prefix_join",S.includes("source5.symm.trans selectedHead"));
  ck("source.terminal_bit_one",S.includes("have kOne : k=1 := by omega")&&S.includes("abit,bbit,cbit,rbit,kbit,bc,rc,rk,source5,raw"));
  ck("source.bridge_both_directions",S.includes("change wordPrefix (columnSum z R) 5 ∈")&&S.includes("change wordPrefix (columnSum z R) 5=[14,16,12,18,9] at selected"));
  const colsDecl="def cols (q : Nat → Nat) (i : Nat) : Nat → List Nat\n  | 0 => []\n  | n+1 => q i :: cols q (i+1) n";
  const segDecl="def segment (q : Nat → Nat) (start : Nat) : Nat → List Nat\n  | 0 => []\n  | n + 1 => q start :: segment q (start + 1) n";
  const wpDecl="def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k";
  ck("bridge.exact_cols_definition",B.cols_source.includes(colsDecl)&&B.cols_source.includes("namespace DecimalPrefixCylinderAncestry"));
  ck("bridge.exact_prefix_definitions",B.prefix_source.includes(segDecl)&&B.prefix_source.includes(wpDecl)&&B.prefix_source.includes("namespace SevenColumnProjection"));


  const names="sameCan,sameHead,wide,currentClock,z,R,a,b,c,r,k,canZ,ad,wideR,width,oldClock,next,maps,one,abit,bbit,cbit,rbit,kbit,bc,rc,rk,source5,raw,low1,low2,low3,low4,low5,far1,far2,far3,far4,far5,actualTerminal,terminal,cut1,cut2,cut3,cut4,cut5,sixth,corner".split(",");
  const rcStart=S.indexOf("rcases history with ⟨");
  const rcNames=S.slice(rcStart+"rcases history with ⟨".length,S.indexOf("⟩",rcStart)).split(",").map(norm);
  const ctorStart=S.lastIndexOf("exact ⟨sameCan");
  const ctor=S.slice(ctorStart+"exact ⟨".length,S.indexOf("⟩",ctorStart)).split(",").map(norm);
  ck("proof.all48_old_components",names.length===48&&same(rcNames,names));
  ck("proof.same54_constructor",ctor.length===54&&same(ctor,[...names,"aOne","bOne","cOne","rOne","kOne","selectedHead"]));
  for(let i=1;i<=4;i++)ck("proof.bit_coordinate:"+i,S.includes("xs.getD "+i+" 0) headsEqual"));
  const bad=T.match(/^def badGrowingPrefixes[^=]*:= (\[[^\n]+\])$/m);
  if(!bad)throw new Error("Missing literal certificate prefix list");
  const ten=[...JSON.parse(bad[1]),[14,16,12,18,9]];
  ck("certificate.exact_literal_ten",ten.length===10&&new Set(ten.map(x=>JSON.stringify(x))).size===10);
  const profiles=JSON.parse(B.original_profiles).residual_fifth9_local.complete_profiles;
  ck("profiles.existing_complete16",profiles.length===16);
  for(let i=0;i<profiles.length;i++){
    const row=profiles[i];
    ck("profiles.original_prefix_membership:"+i,ten.some(x=>same(x,row.source)));
  }
  ck("profiles.same_ten_prefix_set",same([...new Set(profiles.map(x=>JSON.stringify(x.source)))].sort(),ten.map(x=>JSON.stringify(x)).sort()));
  const chosen=profiles.filter(x=>same(x.source,[14,16,12,18,9]));
  ck("profiles.selected_actual_terminal",chosen.length===1&&same(chosen[0].far,[1,1,1,1])&&chosen[0].terminal===1);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.s512-selected.source-author-check.v1",status:failed.length?"AUTHOR_FINDING":"SOURCE_API_CHECKS_PASSED_PLAN_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,findings:failed,source:H.pin(S),audit:H.pin(A),counts:{full_theorems:1,predicate_bodies:1,old_inner_fields:37,selected_inner_fields:43,old_constructor_components:48,new_constructor_components:54},qualification:"Source/type/same-witness checks only. Original sixteen profiles are read, not regenerated. No finite inverse layer or accepted proof is recomputed. Exact union plan is supplied separately. All new targets and certificate parents remain source-only.",native_actions:0,accepted_proof_replays:0,new_profile_enumerations:0,object_reads:0,host_actions:0,ref_actions:0};
};
