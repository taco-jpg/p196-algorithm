"use strict";
const tables = {"pairNine":[[14,1,0,0,0],[14,1,1,0,0],[9,0,1,1,0],[9,1,0,0,1],[4,0,0,1,1],[4,0,1,1,1]],"pairAfterFour":[[11,1,0,0,1],[11,1,1,0,1],[2,0,0,1,0],[2,0,1,1,0],[7,0,0,1,1],[7,0,1,1,1],[16,1,0,1,1],[16,1,1,1,1]],"pairAfterEight":[[1,0,0,0,1],[1,0,1,0,1],[10,1,0,0,1],[10,1,1,0,1],[6,0,0,1,1],[6,0,1,1,1],[15,1,0,1,1],[15,1,1,1,1]],"pairAfterSeven":[[7,0,0,1,0],[7,0,1,1,0],[16,1,0,1,0],[16,1,1,1,0]],"afterSeventeen":[[6,0,0,0,0],[6,0,1,0,0],[15,1,0,0,0],[15,1,1,0,0]],"cut3":[[2,0,0,0,0],[2,0,1,0,0],[11,1,0,0,0],[11,1,1,0,0]],"cut4":[[0,0,0,0,1],[0,0,1,0,1],[9,1,1,0,1]],"cut5":[[9,0,0,0,1],[18,1,0,0,1],[18,1,1,0,1]],"cut6":[[7,0,0,1,1],[7,0,1,1,1],[16,1,0,1,1],[16,1,1,1,1]],"centralAfter":[[8,0,0,1,0],[8,0,1,1,0],[17,1,0,1,0],[17,1,1,1,0]],"[]":[]};
const transitions = [{"name":"eight_sixteen_reject","source":"pairAfterEight","target":"[]","out":16},{"name":"seventeen_entry","source":"pairAfterFour","target":"afterSeventeen","out":17},{"name":"seventeen_seven_reject","source":"afterSeventeen","target":"[]","out":7},{"name":"transition_two","source":"afterSeventeen","target":"cut3","out":16},{"name":"transition_three","source":"cut3","target":"cut4","out":5},{"name":"transition_four","source":"cut4","target":"cut5","out":9},{"name":"transition_five","source":"cut5","target":"cut6","out":13},{"name":"transition_six","source":"cut6","target":"centralAfter","out":11}];
function pairCell(s,x,bits,out){
 const bn=bits&1,pn=(bits>>1)&1,q=n=>(n-n%10)/10,P=(x+s[1])%10+(s[0]+s[2])%10;
 if(s[2]!==q(x+bn)||s[4]!==q(P+pn)||(P+s[3])%10+(P+pn)%10!==out)return null;
 return[x,q(x+s[1]),bn,q(P+s[3]),pn];
}
const keys = rows => rows.map(s=>s.join(",")).sort();
const result = transitions.map(t=>{
  const next = new Map(); let candidates=0,valid=0;
  for(const state of tables[t.source]) for(let x=0;x<19;x++) for(let bits=0;bits<4;bits++){
    candidates++; const s=pairCell(state,x,bits,t.out);
    if(s){valid++;next.set(s.join(","),s);}
  }
  const states=[...next.values()];
  if(JSON.stringify(keys(states))!==JSON.stringify(keys(tables[t.target]))) throw Error(t.name);
  return {...t,candidates,valid,states};
});
if(result.reduce((n,x)=>n+x.candidates,0)!==2888) throw Error("candidate count");
if(!tables.centralAfter.every(s=>s[3]===1&&s[4]===0)) throw Error("terminal ports");
console.log(JSON.stringify({status:"NEW_CELL_ARITHMETIC_ONLY_NOT_NATIVE_LEAN",accepted_prefix_reexecutions:0,result},null,2));
