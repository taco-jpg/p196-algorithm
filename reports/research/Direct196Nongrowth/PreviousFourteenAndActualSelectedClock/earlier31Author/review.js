function reviewEarlier31(input) {
  const {H,U}=new Function(input.utilities+"return{H,U};")();
  const checks=[];const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});};
  const norm=s=>s.replace(/\s+/g," ").trim();
  const endpoint="earlier_eleven_previous_fourteen_forced";
  const parentName="earlier_eleven_following_four_D_profiles";
  const obstacleName="growing_previous_nine_mixed_zero_backs_impossible";
  const sig=U.signature(input.source,endpoint), ps=U.signature(input.parent,parentName), as=U.signature(input.audit,"audit_"+endpoint);
  const decl=U.decl(input.source,endpoint),body=decl.slice(decl.indexOf(":= by")+5);
  const os=U.signature(input.obstruction,obstacleName);
  check("source exact",H.textPin(input.source).git_blob==="8342aab6b24818dd47c57b12e4bf8c6d0d450258");
  check("audit exact",H.textPin(input.audit).git_blob==="aeecd401cde529318a7508e3a6414cd906389548");
  check("parent exact",H.textPin(input.parent).git_blob==="ac5d9f45472490a0a6b1b197e1ab874bab7392ff");
  check("obstruction exact",H.textPin(input.obstruction).git_blob==="851afd1f45eb83a3a334ac9a015816b4e78236cc");
  check("full31",sig.names.length===31,sig.names);
  check("unchanged original29 names",JSON.stringify(sig.names.slice(0,29))===JSON.stringify(ps.names));
  check("unchanged original29 groups",norm(sig.groups.slice(0,-2).join(" "))===norm(ps.groups.join(" ")));
  check("explicit next room",norm(sig.groups.at(-2))==="(hNextRoom : i+1<N)");
  check("same two next maps",norm(sig.groups.at(-1))==="(hNextMaps : nextColumns m N (i+1)=k (i+1) ∧ nextColumns k (N+1) (i+1)=j (i+1))");
  const ret=sig.returnType.trim();let depth=0,end=-1;
  for(let i=0;i<ret.length;i++){if(ret[i]==="(")depth++;else if(ret[i]===")")depth--;if(depth===0){end=i;break;}}
  check("whole parent result retained",ret[0]==="("&&end>0&&norm(ret.slice(1,end))===norm(ps.returnType));
  check("exact added consequence",norm(ret.slice(end+1))==="∧ ("+norm(input.consequence)+")");
  check("audit domain unchanged",norm(as.binderText)===norm(sig.binderText));
  check("audit return exact",norm(as.returnType)===norm(sig.returnType));
  check("audit full application",input.audit.includes("exact P196.Direct196Nongrowth.EarlierElevenPreviousFourteen."+endpoint+" "+sig.names.join(" ")));
  check("parent supplied29",norm(body).includes(parentName+" "+ps.names.join(" ")));
  check("one parent invocation",(body.match(new RegExp(parentName,"g"))||[]).length===1);
  check("parent retained in proof",body.includes("refine ⟨hParent,?_⟩"));
  check("obstruction full17",os.names.length===17,os.names);
  check("one next-index obstruction",norm(body).includes(obstacleName+" m k j N (i+1) hm hk hj ⟨by omega,hNextRoom⟩ hGrowth.1 hNG.1 hNextMaps.1 hNextMaps.2 (by simpa only [hIndex] using hM) ⟨hML,hKL⟩ (by simpa only [hIndex] using hMB) ⟨hKB,hJB⟩"));
  check("natural predecessor transport",body.includes("have hIndex : (i+1)-1=i := by omega"));
  check("all eleven alternatives split",body.includes("rcases hParent.2 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10"));
  check("four six-inlet obstruction applications",(body.match(/exact hNoNine \(by omega\) \(by omega\) \(by omega\) \(by omega\) \(by omega\) \(by omega\)/g)||[]).length===4);
  check("seven survivor branches",(body.match(/^  · omega$/gm)||[]).length===7);
  check("eleven input rows",input.groups.length===11);
  for(let i=0;i<4;i++){const a=input.groups[i].tuple;check("excluded row "+i,[a[1],a[14],a[15],a[16],a[20],a[21]].join(",")==="9,1,0,0,0,0");}
  check("seven common survivor invariants",input.groups.slice(4).every(g=>[0,1,2,14,15,16,17,18,19].map(i=>g.tuple[i]).join(",")==="14,18,11,1,1,1,0,0,1"));
  check("six F values",JSON.stringify([...new Set(input.groups.slice(4).map(g=>g.tuple[6]))].sort((a,b)=>a-b))==="[0,3,7,8,9,12]");
  check("all retained M following free",input.groups.slice(4).every(g=>new Set(g.free_ports.map(x=>x[0])).size===2));
  const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no proof holes or new axioms",!/^\s*(axiom|opaque)\b|\b(sorry|admit)\b/m.test(strip(input.source+"\n"+input.audit)));
  check("no scalar or helper duplication",!/\bprivate theorem\b|\btheorem\s+(?!earlier_eleven_previous_fourteen_forced\b)/.test(strip(input.source)));
  check("metadata matches",input.metadata.full_arity===31&&input.metadata.source.git_blob===H.textPin(input.source).git_blob&&input.metadata.audit.git_blob===H.textPin(input.audit).git_blob);
  const findings=[
    "Original29 caller domain is unchanged; only next room and the two same next maps are added.",
    "The complete29 return is retained literally in the first conjunction.",
    "The M9 obstruction is applied at i+1, with explicit Nat predecessor transport.",
    "Current M reflected bit at i+1 is not fixed by the obstruction application.",
    "Each of the four removed rows supplies all six local obstruction inlets.",
    "Seven parent rows share the returned previousF14/currentM18/K11 and lower-carry consequences.",
    "All seven retained rows still admit both following M reflected values.",
    "No complete actual-196 instance or global prefix exhaustion is proved by this generic composition.",
    "This comparison checks source contracts and finite supplied rows, not Lean elaboration.",
    "Parent29 and prerequisite17 native validation remains separate; no previous source review or native run is replayed."
  ];
  return {schema:"p196-earlier31-author-source-review-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL",checks,findings,counts:{checks:checks.length,findings:findings.length,supplier_operands:46,local_obstruction_operands:24,audit_operands:31},native:null,source_changes:0,audit_changes:0};
}