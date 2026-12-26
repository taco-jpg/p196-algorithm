function reviewMirroredFourR1(raw,originalController,decoded,sha,git){
 const packet=JSON.parse(raw),checks=[];const ck=(ok,label)=>{if(!ok)throw Error(label);checks.push({name:label,pass:true});};
 const identity=s=>({bytes:unescape(encodeURIComponent(s)).length,sha256:sha(s),git_blob:git(s)});
 ck(git(raw)==="32e72832f2428b3faef9a7eb6c128faf2f9e5e34"&&sha(raw)==="e7816d16f27764b01964367ea906ad6ca7c880d118e68f42ddfbc6a65b260586","exact R1 packet");
 ck(Object.keys(packet.files).length===19,"complete nineteen member packet");
 for(const [path,f]of Object.entries(packet.files)){const id=identity(f.content);ck(id.bytes===f.bytes&&id.sha256===f.sha256&&id.git_blob===f.git_blob,"exact packet member "+path);}
 const source=packet.files["ElevenFiveFourMirroredFourSmallFollowing.lean.txt"].content,audit=packet.files["ImportedAudit.lean.txt"].content;
 const old=originalController.files["sources/ElevenFiveFourMirroredFourSmallFollowing.lean.txt"].content,oldAudit=originalController.files["audits/ElevenFiveFourMirroredFourSmallFollowing.lean.txt"].content;
 ck(sha(old)==="82da5130269531fee3e5f5c42583c116a49788fa810ca3a67e51ae3a9ba12668","exact original source");
 ck(audit===oldAudit&&sha(audit)==="a97c77b7ca5c4d300f4389d116205ff05e23812ebb98503384976874735a3ac4","full3 audit byte unchanged");
 ck(identity(source).sha256===packet.source.sha256&&identity(source).bytes===28657,"exact changed source");
 const oldPacket=packet.files["history/ORIGINAL_SOURCE_PACKET.json"].content,oldReview=packet.files["history/root_source_review.json"].content;
 ck(git(oldPacket)==="d38f38c1c0998b6d016da49a8a56fef85d5e2f76","whole original packet preserved");
 ck(git(oldReview)==="4b4399da32e84ac16b9fe3d6f30a6e940da9e23d","original independent Root206+22 review preserved");
 const repair=JSON.parse(packet.files["REPAIR.json"].content);
 function blocks(text){const matches=[...text.matchAll(/^(?:private )?theorem (\w+)/gm)],out={};for(let i=0;i<matches.length;i++){const start=matches[i].index,tail=i+1<matches.length?matches[i+1].index:text.indexOf("\n#print axioms",start);out[matches[i][1]]=text.slice(start,tail<0?undefined:tail).trimEnd();}return out;}
 const a=blocks(old),b=blocks(source),names=["physical_low_zero_one_back_zero_zero_one","physical_mirrored_low_zero_one_rows","physical_mirrored_four_incoming_rows"];
 for(const name of names){ck(a[name].split(" := by")[0]===b[name].split(" := by")[0],"unchanged complete public statement "+name);}
 for(const name of names.slice(0,2))ck(a[name]===b[name],"unchanged complete public proof "+name);
 ck(repair.public_proof_replacements.length===8,"eight literal public-proof substitutions");
 let restored=b[names[2]];
 for(const [i,x]of repair.public_proof_replacements.entries()){ck(restored.split(x.new.trimEnd()).length===2,"unique public proof replacement "+i);restored=restored.replace(x.new.trimEnd(),x.old.trimEnd());}
 ck(restored===a[names[2]],"exact inverse restores entire original third theorem");
 ck(!/\bomega\b/.test(b[names[2]].split(" := by")[1]),"third public proof has no arithmetic tactic over large row context");
 for(const name of["back_equation","growth_identity","small_following_input","two_incoming_e_profile","remaining_incoming_e_profile"])ck(a[name]===b[name],"unchanged private dependency "+name);
 const added=Object.keys(b).filter(n=>!a[n]);ck(added.length===8,"exact eight new small helpers");
 const wanted={
 bounded_bit_cases:"(n : Nat) (hn : n≤1) :\n    n=0 ∨ n=1",
 incoming_rooms:"(E L k : Nat)\n    (hLE : L=E+1) (hRoom : k+1<E) :\n    k<E ∧ k<L ∧ k+1<L",
 incoming_balance_scalar:"(a out epsilon nu ell x : Nat)\n    (hGrowth : x+10*epsilon=out+(3+9*epsilon)+nu)\n    (hColumn : out+10*ell=a+epsilon) :\n    a+nu+3=x+10*ell",
 incoming_two_balance_scalar:"(a nu ell x : Nat)\n    (hBalance : a+nu+3=x+10*ell) (hTwo : x=2) :\n    a+nu+1=10*ell",
 next_growth_lower_scalar:"(x out nu : Nat)\n    (hGrowth : x+10*0=out+9+nu) :\n    9≤x",
 zero_back_lower_nine_scalar:"(x eta : Nat)\n    (hBack : 0=(x+eta)/10) (hLower : 9≤x) :\n    x=9 ∧ eta=0",
 next_reflected_index:"(L k : Nat) :\n    L-1-(k+1)=L-((k+1)+1)",
 zero_back_eighteen_impossible:"(theta : Nat)\n    (hBack : 0=(18+theta)/10) : False"
 };
 for(const [name,type]of Object.entries(wanted)){ck(b[name]==="private theorem "+name+" "+type+" := by\n  omega","exact reviewed small arithmetic helper "+name);ck(!/\b(carry|nextColumns|Admissible)\b/.test(b[name]),"small helper only Nat arithmetic "+name);}
 const scalar=b.mirrored_six_row_scalar;
 ck(scalar.split(" := by")[0]===a.mirrored_six_row_scalar.split(" := by")[0],"entire private six-row statement unchanged");
 const branches=scalar.split("\n  · ").slice(1);ck(branches.length===24,"same exact24 branches");
 const rows=[];let i=0;
 for(const x of[2,3,4])for(const eta of[0,1])for(const theta of[0,1])for(const phi of[0,1]){
   const t=x%10+(x+eta)%10,r=(t+1)%10+(t+theta)%10,q=r%10+(r+phi)%10,br=branches[i++],valid=[9,10,11,14].includes(q);
   ck(br.includes("change t="+t+" at hT")&&br.includes("change r="+r+" at hR")&&br.includes("change q="+q+" at hQ"),"closed typed reductions "+[x,eta,theta,phi].join("/"));
   ck((br.match(/\bsubst\b/g)||[]).length===3,"three actual scalar substitutions "+i);
   ck(valid?/\n    decide$/.test(br):br.includes("exact False.elim ((by decide : ¬(("+q+" : Nat)=9 ∨ "+q+"=10 ∨ "+q+"=11 ∨ "+q+"=14)) hCover)"),"closed branch proof "+i);
   if(valid)rows.push([x,t,r,q,eta,theta,phi]);
 }
 ck(JSON.stringify(rows)===JSON.stringify([[2,4,9,9,0,0,1],[3,6,14,9,0,1,1],[3,7,15,10,1,0,0],[3,7,15,11,1,0,1],[4,8,17,14,0,0,0],[4,9,9,9,1,0,1]]),"exact six original surviving rows");
 ck(!/\bomega\b/.test(scalar),"no broad arithmetic in scalar branch proof");
 ck((source.match(/^import /gm)||[]).length===1&&source.startsWith("import P196.Foundations.LychrelDigitSums\n"),"same sole import");
 ck(!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(source),"no admitted or unchecked proof mechanism");
 ck(source.includes("set_option maxHeartbeats 4000000")&&source.includes("set_option maxRecDepth 100000")&&!source.includes("set_option maxHeartbeats 0"),"original finite source settings");
 const pref="r91-mirrored-four-small-following-run/modules/00-ElevenFiveFourMirroredFourSmallFollowing/evidence/";
 ck(packet.files["failure/compile.log"].content===decoded.files[pref+"compile.log"].text,"exact original panic log");
 ck(packet.files["failure/compile.json"].content===decoded.files[pref+"compile.json"].text,"exact original failed compile receipt");
 ck(sha(packet.files["failure/whole-original.log"].content)==="47e68d1d1d75ec85b221c2e3c000aaf74c8a287f4ce9fcb718fb76e8d91fbb13","whole original job log preserved");
 const newThird=b[names[2]];
 for(const needle of[
 "incoming_balance_scalar (e k) (output e k) (carry e (E-(k-1)))\n      (carry e (E-k)) (carry e (k+1)) (u k) hEGrowth hEColumn",
 "incoming_two_balance_scalar (e k) (carry e (E-k)) (carry e (k+1))\n        (u k) hBalance hTwo",
 "next_growth_lower_scalar (u (k+1)) (output e (k+1))\n        (carry e (E-(k+1))) hNextGrowth",
 "zero_back_lower_nine_scalar (u (k+1))\n      (carry u (L-((k+1)+1))) hNextUBack hLower",
 "have hTEighteen : T (k+1)=18 := hNextTF",
 "exact zero_back_eighteen_impossible (carry T (L-((k+1)+1))) hNextTBack"
 ])ck(newThird.includes(needle),"actual unchanged carry facts supplied to "+needle.split("\n")[0]);
 const findings=[
 "All three public statements and the complete full3 imported audit are byte-identical; the first two public proofs are byte-identical.",
 "The exact inverse of eight substitutions restores the original third public theorem. No history premise, room premise or reflected cut is altered.",
 "The scalar proof retains exactly the original 3*2*2*2 split. Each branch reduces T/R/Q definitionally; six original rows survive and18 exact Q-cover contradictions close.",
 "The incoming balance helper follows by eliminating output between the actual growth and column equations. The U2 helper specializes only the same balance.",
 "The room helper derives k<E, k<L and k+1<L from L=E+1 and k+1<E, without increasing the required room.",
 "The next growth equation forces nextU>=9. Its retained zero reflected carry forces nextU=9 and inner carry0.",
 "Actual low0/inner0 emission then yields nextT=18 by definitional reduction; its retained zero reflected carry contradicts (18+theta)/10=0.",
 "Both original E-profile private proofs and all five remaining physical rows stay unchanged.",
 "No memory or speed improvement is claimed before a new native run. The original panic identifies no theorem or line."
 ];
 return{schema:"p196-root-independent-mirrored-four-r1-source-delta-v1",status:"PASS_SOURCE_DELTA_NATIVE_PENDING",reviewer:"/root",source_author:"/root/direct196_frontier",packet:identity(raw),source:identity(source),audit:identity(audit),original_source:identity(old),original_independent_review:identity(oldReview),module:packet.module,endpoints:names.map(n=>packet.module+"."+n),checks,check_count:checks.length,mathematical_findings:findings,mathematical_finding_count:findings.length,requested_source_corrections:[],native_executions:0,old_native_executions:0,original_provider_acquisitions:0,original_failure_custody:"362b41db38326f9011aa86871f7c6d77d09f7e6e",limitations:["Lean compilation, same-object replay and full3 imported audit remain pending.","P196 remains unresolved."]};
}