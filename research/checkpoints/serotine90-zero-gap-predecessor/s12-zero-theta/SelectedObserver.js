function zeroThetaFirst(I,U){
const P=Function(I.text_extractor+";return {stripComments,norm,theorem,colonAt,names,balancedAt};")(),N=P.norm,out=[],check=(name,pass,evidence)=>out.push({name,pass:!!pass,evidence});
function unp(s){s=s.trim();while(s.startsWith("(")){const p=P.balancedAt(s,0);if(p.end!==s.length)break;s=p.inner.trim();}return s;}
function split(s){s=unp(s);let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;else if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("No conjunction");}
function witness(s){s=unp(s);const m=/^∃\s+r\s+R\s+c\s+C\s+e\s+K\s*,/.exec(s);if(!m)throw Error("Witness");return s.slice(m[0].length).trim();}
function aud(b){const s=P.stripComments(b),m=/\bexample\b/.exec(s),st=m.index+7,c=P.colonAt(s,st),en=s.indexOf(" := by",c);return{header:s.slice(st,c).trim(),result:s.slice(c+1,en).trim(),names:P.names(s.slice(st,c))};}
const S=P.theorem(I.selected.source.body,"actual196_s12_fifth_zero_theta"),B=P.theorem(I.providers.remaining.body,"actual196_s12_fifth_remaining_ports"),A=aud(I.selected.audit.body),BA=aud(I.providers.remaining_audit.body),EF=P.theorem(I.providers.EF.body,"actual196_twelve_eighteen_fourth_carry_bound");
const ss=split(S.result),sr=split(ss[1]),as=split(A.result),ar=split(as[1]),ow=witness(split(B.result)[1]),aw=witness(split(BA.result)[1]),ns=split(witness(sr[1])),na=split(witness(ar[1]));
check("All nine selected and provider source/audit bytes exact",[...Object.values(I.selected),...Object.values(I.providers)].every(x=>{const h=U.rawIdentity(U.utf8Encode(x.body));return h.computed_git_blob===x.pin.git_blob&&h.bytes===x.pin.bytes&&h.sha256===x.pin.sha256;}));
check("Original full12 header unchanged in source and audit",S.names.length===12&&N(S.header)===N(B.header)&&N(S.header)===N(A.header)&&N(BA.header)===N(B.header),S.names);
check("Whole source parent literal first conjunct",N(unp(ss[0]))===N(unp(B.result)));
check("Whole expanded audit parent literal first conjunct",N(unp(as[0]))===N(unp(BA.result)));
check("Unconditional exact same B4 not14 clause",N(sr[0])===N("columnSum d H 4 ≠ 14")&&N(ar[0])===N(sr[0]));
check("Complete source SAME witness retained",N(unp(ns[0]))===N(unp(ow)));
check("Complete audit SAME witness retained",N(unp(na[0]))===N(unp(aw)));
const body="(b = 14 ∨ b = 15 ∨ b = 16) → (b = 15 ∨ b = 16) ∧ 9 ≤ K ∧ r 4 = 7 ∧ c 4 = 3 ∧ e 3 = 3 ∧ e 4 = 0 ∧ carry e (K-3) = 0 ∧ carry e (K-4) = 0 ∧ carry e 4 = 0 ∧ carry e 5 = 0 ∧ carry r 5 = 0 ∧ carry c 5 = 0 ∧ carry c (L-5) = 0 ∧ ((b = 15 ∧ carry r (L-5) = 0) ∨ (b = 16 ∧ carry r (L-5) = 1))";
const D=I.selected.source.body.slice(I.selected.source.body.indexOf("def ZeroThetaS12FifthPorts"),I.selected.source.body.indexOf("private theorem small_not_high"));
check("Exact conditional port predicate",N(D.slice(D.indexOf(":=")+2))===N(body));
const app="(columnSum r R) (columnSum c C) (columnSum e K) R K (columnSum d H 4)";
check("New source predicate uses SAME r R c C e K",N(ns[1])===N("ZeroThetaS12FifthPorts "+app));
check("Entire new audit predicate explicitly expanded",N(na[1])===N("(fun (r c e : Nat → Nat) (L K b : Nat) => "+body+") "+app));
check("Same canonical E and existing bit ports feed full13 bound",EF.names.length===13&&S.proof.includes("actual196_twelve_eighteen_fourth_carry_bound\n    (t-3) K (carry (columnSum e K) (K-2)) (carry (columnSum e K) (K-3))\n    e hK5 hEpsilon hTheta he hHeadE hE1 hE2 hE3"));
check("Theta1 contradiction uses same E4 small bound",S.proof.includes("hRemaining hB")&&S.proof.includes("exact small_not_high _ hE4 (hEF.2.2 hOne).2")&&S.proof.includes("apply bit_zero _ hTheta"));
check("All retained results copied before destructuring",S.proof.includes("have hRetained := hOld")&&S.proof.includes("have hWitnessKeep := hWitness")&&S.proof.includes("exact ⟨hRetained,hNeFourteen,r,R,c,C,e,K,⟨hWitnessKeep,hRemaining⟩,hNew⟩"));
check("B14 exclusion derives from same conditional witness",S.proof.includes("exact ne_fourteen _ (hNew (Or.inl h14)).1 h14"));
check("New public proof is solver-free",!/\bomega\b/.test(S.proof));
const clean=P.stripComments(I.selected.source.body)+"\n"+P.stripComments(I.selected.audit.body);
check("No placeholders new axioms or unsafe declarations",!/\b(sorry|admit|axiom|unsafe)\b/.test(clean));
return{schema:"p196.s12-zero-theta.author-first.v1",status:out.every(x=>x.pass)?"PASS_STATIC_ONLY":"STATIC_CHECK_FAILED",passed:out.filter(x=>x.pass).length,total:out.length,checks:out,native_invocations:0,python_parser_invocations:0,lean_parser_invocations:0,enumeration_runs:0};
}