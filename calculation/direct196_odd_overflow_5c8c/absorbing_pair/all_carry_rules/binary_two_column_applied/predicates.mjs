// Source-only selector; never an unconditional actual-orbit certificate.
// Port order is R,P,L,K,J,I,H,G,F,E; each port is [low,high,delay.toNat].
export function matchesOuterOneOneEtaZero(states, overflow) {
  const pattern=[1,1,0,0,0,0,1,0,1,0];
  if(!Array.isArray(states)||states.length!==10||
     !Array.isArray(overflow)||overflow.length!==10||
     overflow.some((x,i)=>x!==pattern[i])) return false;
  if(states.some(p=>!Array.isArray(p)||p.length!==3||
      p.some(x=>!Number.isSafeInteger(x)||x<0))) return false;
  const p=states[1], suffix=[[1,1,0],[1,0,0],[0,0,0],[1,1,0],
    [1,0,8],[1,1,0],[1,1,0],[0,0,0]];
  if(p[0]!==0||p[1]>1||p[2]!==8+p[1]) return false;
  return suffix.every((q,i)=>q.every((v,j)=>states[i+2][j]===v));
}
export function hasTwoPhysicalColumns(cut, widthsPThroughE) {
  return Number.isSafeInteger(cut)&&cut>=0&&
    Array.isArray(widthsPThroughE)&&widthsPThroughE.length===9&&
    widthsPThroughE.every(w=>Number.isSafeInteger(w)&&cut+1<w);
}
// A consumer must additionally bind both columns to the SAME actual rows,
// obtain every Transition and emit equality from full-column semantics,
// and supply the first D coefficient in {0,11}. The second need not be binary.
