
function buildTripleNineLiteralTypes() {
  const par=x=>"("+x+")";
  const app=(fn,x)=>fn+" "+par(x);
  const U="U", T="(nextColumns U L)", R="(nextColumns (nextColumns U L) L)";
  const Q="(nextColumns (nextColumns (nextColumns U L) L) L)";
  const car=(fn,x)=>"carry "+fn+" "+par(x);
  const value=(fn,x)=>app(fn,x);
  const m=(x,b)=>"("+value("P",x)+"="+b+"+9*"+car("P","W-("+x+")")+" ∧ "+
    car("P","("+x+")+1")+"="+car("P","W-("+x+")")+")";
  const row=(x,nineOnly,extraRoom)=>"("+par(x)+(extraRoom?"+1":"")+"<W ∧ "+
    (nineOnly?m(x,9):"("+m(x,0)+" ∨ "+m(x,9)+")")+" ∧\n"+
    [value(U,x)+"=9",value(T,x)+"=9",value(R,x)+"=9",value(Q,x)+"=9",
     car(U,x)+"=0",car(T,x)+"=1",car(R,x)+"=0",
     car(U,"L-(("+x+")+1)")+"=1",car(T,"L-(("+x+")+1)")+"=0",car(R,"L-(("+x+")+1)")+"=1"].join(" ∧\n")+" )";
  const edge=x=>"("+m(x,0)+" ∧ "+m("("+x+")+1",9)+") ∨ ("+m(x,9)+" ∧ "+m("("+x+")+1",0)+")";
  const exit=x=>{
    const u=value(U,x),t=value(T,x),r=value(R,x),q=value(Q,x);
    const a=car(U,"L-(("+x+")+1)"),b=car(T,"L-(("+x+")+1)"),c=car(R,"L-(("+x+")+1)");
    return "("+par(x)+"+1<W ∧\n∃ exitBase, 3≤exitBase ∧ exitBase≤5 ∧ "+m(x,"exitBase")+" ∧ "+u+"=9+exitBase ∧\n"+
    [car(U,x)+"=0",car(T,x)+"=1",car(R,x)+"=0",car(U,"L-("+x+")")+"=1",car(T,"L-("+x+")")+"=0",car(R,"L-("+x+")")+"=1",
     a+"≤1",b+"≤1",c+"≤1",
     t+"="+u+"%10+("+u+"+"+a+")%10",
     r+"=("+t+"+1)%10+("+t+"+"+b+")%10",
     q+"="+r+"%10+("+r+"+"+c+")%10",
     "("+u+"+"+a+")/10=1","("+t+"+"+b+")/10=0","("+r+"+"+c+")/10=1"].join(" ∧\n")+")";
  };
  const frame=x=>row(x,false,false),entry=x=>row(x,true,true);
  const step="("+frame("i+1")+" ∧ ("+edge("i")+")) ∨ ("+m("i",9)+" ∧ "+exit("i+1")+")";
  const finite="∃ finish, i≤finish ∧ finish+2<W ∧\n"+
    "(∀ s, i≤s → s≤finish → "+frame("s")+") ∧\n"+
    "(∀ s, i≤s → s<finish → ("+edge("s")+")) ∧\n"+
    m("finish",9)+" ∧ "+exit("finish+1");
  return {frame:frame("i"),entry:entry("i"),step,finite};
}
