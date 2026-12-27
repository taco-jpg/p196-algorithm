function buildPrecenterFrames(I){
const checks=[],ck=(name,ok,detail={})=>{checks.push({name,passed:!!ok,detail});if(!ok)throw Error(name);};
const list=a=>"["+a.join(", ")+"]";
const qList=(q,n)=>list(Array.from({length:n},(_,i)=>q+" "+i));
const lowList=(q,n)=>list(Array.from({length:n},(_,i)=>"carry "+q+" "+i));
const backList=(q,L,n)=>list(Array.from({length:n},(_,i)=>"backCarry "+q+" "+L+" "+i));
const profiles=[];let source="";
ck("exact Foundation",H.textPin(I.foundation_raw).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ck("sixteen finite local templates",I.frames.length===16);
for(const T of I.frames){
 const n=T.q.length,lo=[0],ba=Array(T.boundary+1).fill(null);ba[T.boundary]=T.back;
 for(const x of T.q)lo.push(Math.floor((x+lo.at(-1))/10));
 for(let j=T.boundary-1;j>=0;j--)ba[j]=Math.floor((T.q[j]+ba[j+1])/10);
 const g=ba[0];
 ck(T.name+" binary carries",[...lo,...ba].every(x=>x===0||x===1));
 ck(T.name+" prefix within bounded window",n<=13&&T.boundary<=13);
 ck(T.name+" actual outgoing alignment has every needed carry",g===1?T.boundary>=n-1:T.boundary>=n);
 const out=T.q.map((x,j)=>(x+lo[j])%10+(g===0?(x+ba[j+1])%10:j===0?1:(T.q[j-1]+ba[j])%10));
 ck(T.name+" output coefficients admissible bounds",out.every(x=>0<=x&&x<=18));
 profiles.push({...T,low:lo,back_values:ba,grow:g,out});
 source+="private theorem frame_"+T.name+" (q : Nat → Nat) (L : Nat)\n";
 source+="    (ha : Admissible L q) (hRoom : 14 ≤ L)\n    (hPrefix : "+qList("q",n)+" = "+list(T.q)+")\n";
 source+="    (hBoundary : backCarry q L "+T.boundary+" = "+T.back+") :\n";
 source+="    carry q L = "+g+" ∧\n    "+lowList("q",n+1)+" = "+list(lo)+" ∧\n    "+backList("q","L",T.boundary+1)+" = "+list(ba)+" ∧\n";
 source+="    "+list(Array.from({length:n},(_,i)=>"nextColumns q L "+i))+" = "+list(out)+" := by\n";
 for(let j=0;j<n;j++)source+="  have hq"+j+" : q "+j+" = "+T.q[j]+" := by\n    have he := congrArg (fun xs : List Nat => xs["+j+"]?.getD 0) hPrefix\n    exact he\n";
 source+="  have hl0 : carry q 0 = 0 := rfl\n";
 for(let j=0;j<n;j++)source+="  have hl"+(j+1)+" : carry q "+(j+1)+" = "+lo[j+1]+" := by\n    change (q "+j+" + carry q "+j+") / 10 = "+lo[j+1]+"\n    rw [hq"+j+", hl"+j+"]\n";
 source+="  have hb"+T.boundary+" : backCarry q L "+T.boundary+" = "+T.back+" := hBoundary\n";
 for(let j=T.boundary-1;j>=0;j--)source+="  have hb"+j+" : backCarry q L "+j+" = "+ba[j]+" := by\n    simpa only [hq"+j+", hb"+(j+1)+"] using back_step q L "+j+" ha (by omega)\n";
 source+="  have hGrow : carry q L = "+g+" := by\n    simpa only [backCarry, Nat.sub_zero] using hb0\n";
 for(let j=0;j<n;j++){
  source+="  have hn"+j+" : nextColumns q L "+j+" = "+out[j]+" := by\n";
  if(g===1&&j===0)source+="    have he := next_column_overflow_outer q L (by omega) hGrow\n";
  else if(g===1)source+="    have he := growing_balance q L "+j+" ha (by omega) (by omega) hGrow\n";
  else source+="    have he := nongrowing_balance q L "+j+" ha (by omega) hGrow\n";
  source+="    omega\n";
 }
 source+="  refine ⟨hGrow, ?_, ?_, ?_⟩\n";
 source+="  · simp only ["+Array.from({length:n+1},(_,i)=>"hl"+i).join(", ")+"]\n";
 source+="  · simp only ["+Array.from({length:T.boundary+1},(_,i)=>"hb"+i).join(", ")+"]\n";
 source+="  · simp only ["+Array.from({length:n},(_,i)=>"hn"+i).join(", ")+"]\n\n";
}
const find=n=>profiles.find(p=>p.name===n);
for(const [a,b] of [["F86","A6"],["F176","A6"],["F815","A15"],["F1715","A15"],["A6","E6"],["E6","D6"],["D6","U6"],["U6","R6"],["R6","Q6"],["A15","E15"],["E15","D15"],["D15","U15"],["U15","R15"],["R15","Q15"]]){
 const A=find(a),B=find(b);ck(a+" to "+b+" complete retained prefix",JSON.stringify(A.out.slice(0,B.q.length))===JSON.stringify(B.q));
}
ck("F6 final S6",find("Q6").out[6]===13);
ck("F15 final S8",find("Q15").out[8]===8);
ck("F4 disappears after the first step",JSON.stringify(find("F86").out)===JSON.stringify(find("F176").out)&&JSON.stringify(find("F815").out)===JSON.stringify(find("F1715").out));
return{source,profiles:U.json({schema:"p196-precenter-finite-window-profiles-v1",profiles}),report:U.json({schema:"p196-precenter-finite-window-author-check-v1",passed:checks.every(x=>x.passed),checks,qualification:"Finite outer-window transfer templates for arbitrary admissible q and width, conditional on explicit actual boundary carries. No whole-word search or arbitrary interior sampling; uniform barrier proofs are a separate source construction.",native:false,old_graph_replay:false})};
}
