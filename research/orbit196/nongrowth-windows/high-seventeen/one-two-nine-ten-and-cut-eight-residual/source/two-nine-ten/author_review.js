function reviewOneTwoNineTen(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
 const checks=[],findings=[],ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
 for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" whole identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 const s=input.files.source.raw,a=input.files.audit.raw,z=U.signature(s,"three_growing_two_small_nine_ten");
 ck("full22 original interface",z.names.length===22);
 ck("exact full22 binder sequence",z.names.join(" ")==="f a e d N i hf ha he hi0 hi hFG hAG hEG hFA hAE hED hPrev hLow hBackPrev hD hF");
 ck("full imported example",a.includes("example"+z.binderText+" : "+z.returnType+" := by\n  exact "+input.module+".three_growing_two_small_nine_ten "+z.names.join(" ")));
 ck("Foundation-only imports",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ck("source axioms query",s.includes("#print axioms three_growing_two_small_nine_ten"));
 ck("audit axioms query",a.includes("#print axioms "+input.module+".three_growing_two_small_nine_ten"));
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
 ck("all three same point maps",z.binderText.includes("nextColumns f N i=a i")&&z.binderText.includes("nextColumns a (N+1) i=e i")&&z.binderText.includes("nextColumns e (N+2) i=d i"));
 ck("exact three actual previous values",z.binderText.includes("f (i-1)=2 ∧ a (i-1)=7 ∧ e (i-1)=16"));
 ck("exact incoming low001",z.binderText.includes("carry f i=0 ∧ carry a i=0 ∧ carry e i=1"));
 ck("exact previous reflected001",z.binderText.includes("backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=0 ∧\n      backCarry e (N+2) (i-1)=1"));
 ck("same future Dseven/eight",z.binderText.includes("hD : d i=7 ∨ d i=8"));
 ck("same older Fbetween3and10",z.binderText.includes("hF : 3≤f i ∧ f i≤10"));
 ck("no new guard or finite-data premise",!z.binderText.includes("Guard")&&!z.binderText.includes("%")&&!z.binderText.includes("List"));
 ck("only supplied interior room",z.binderText.includes("hi : i<N")&&!z.binderText.includes("i+1<N"));
 for(const n of["back_bit","growing_balance","column_constraints"])ck("literal primitive "+n,U.decl(s,n)===U.decl(input.files.parent.raw,n));
 for(const[n,arity]of[["narrow_e_back",11],["narrow_a_match",14],["narrow_two_seven_rows",22]]){
  const q=U.signature(s,n);ck(n+" full scalar arity",q.names.length===arity);
  const props=q.groups.filter(g=>g.includes(" : ")&&!g.includes(": Nat"));
  ck(n+" nonempty propositions",props.length>0);ck(n+" warning-safe labels",props.every(g=>g.trim().startsWith("(_")));
 }
 const cs=U.signature(s,"column_constraints").returnType;
 for(const[path,want]of[[[2,2,1],"carry q (i+1)≤1"],[[2,2,2,1],"backCarry q L i≤1"],[[2,2,2,2,1],"backCarry q L (i+1)≤1"],[[2,2,2,2,2,2,2,1],"10*backCarry q L i≤q i+backCarry q L (i+1)"],[[2,2,2,2,2,2,2,2],"q i+backCarry q L (i+1)≤10*backCarry q L i+9"]])ck("column projection "+path.join("."),T.compact(T.at(cs,path))===T.compact(want));
 ck("three growing applications",(s.match(/have h[F AE]+Map := growing_balance/g)||[]).length===3);
 ck("exact scalar E result",T.compact(U.signature(s,"narrow_e_back").returnType)===T.compact("e=d+2 ∧ n=1 ∧ b=1"));
 ck("exact scalar A matching",T.compact(U.signature(s,"narrow_a_match").returnType)==="n=b");
 const rows=U.signature(s,"narrow_two_seven_rows").returnType;
 ck("complete three scalar rows",T.split(rows,"∨").length===3);
 ck("public first row9/11/9",z.returnType.includes("f i=9 ∧ a i=11 ∧ e i=9"));
 ck("public second row9/12/10",z.returnType.includes("f i=9 ∧ a i=12 ∧ e i=10"));
 ck("public third row10/3/10",z.returnType.includes("f i=10 ∧ a i=3 ∧ e i=10"));
 ck("full common Erelation and ports",z.returnType.startsWith("e i=d i+2 ∧ carry e (i+1)=1 ∧ backCarry e (N+2) i=1"));
 ck("exact returned SAME scalar result",s.includes("exact ⟨hER.1,hER.2.1,hER.2.2,hRows⟩"));
 const lr=JSON.parse(input.files.linear_report.raw);
 ck("nine new universal implications",lr.implications===9);ck("443 complete negated clauses",lr.counterexample_clauses===443);
 ck("460 exact linear checks",lr.checks.length===460&&lr.native===0);
 findings.push("The incoming three growing maps use the exact SAME f,a,e,d at one index.");
 findings.push("The A-to-E map gives E>=7 from the A low-carry lower bound.");
 findings.push("Dseven/eight and reflected E bounds force E=D+2, E-low-next1 and E-back1.");
 findings.push("E9/10 forces the A low-next and reflected bits equal.");
 findings.push("The F3..10 bound then leaves exactly three full F/A/E and carry rows, hence F9or10.");
 findings.push("The proof uses no future guard beyond the independently supplied Dseven/eight and no finite census premise.");
 findings.push("Nine new universal linear implications close443 negated clauses; prior producers and old reviews are not rerun.");
 findings.push("This full22 source is Foundation-only; actual attachment still belongs to the original24 owner and native compilation is pending.");
 return JSON.stringify({schema:"p196-root370-one-two-nine-ten-author-v1",status:"SOURCE_ONLY_UNCOMPILED",source:input.files.source.pin,audit:input.files.audit.pin,checks:checks.length,findings:findings.length,details:checks,observations:findings,full_arguments:22,rows:3,linear:{report:input.files.linear_report.pin,checks:460,implications:9,counterexample_clauses:443},native:0,P196:"UNDECIDED"},null,2)+"\n";
}
