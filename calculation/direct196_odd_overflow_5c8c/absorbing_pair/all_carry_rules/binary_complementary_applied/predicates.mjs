// Source-only selector; R,P,L,K,J,I,H,G,F,E ports [low,high,delay.toNat].
export function matchesComplementaryEtaOne(states,overflow) {
  const bits=[1,1,0,0,0,0,1,0,1,0];
  const ports=[[1,1,0],[0,0,0],[0,1,0],[1,0,0],[0,1,0],
    [1,1,9],[1,1,0],[1,1,0],[0,0,0]];
  if(!Array.isArray(states)||states.length!==10||
    !Array.isArray(overflow)||overflow.length!==10||
    overflow.some((x,i)=>x!==bits[i]))return false;
  return ports.every((p,i)=>Array.isArray(states[i+1])&&
    states[i+1].length===3&&p.every((x,j)=>states[i+1][j]===x));
}
export function physicalGuard(cut,widthsPThroughE) {
  return Number.isSafeInteger(cut)&&cut>=0&&
    Array.isArray(widthsPThroughE)&&widthsPThroughE.length===9&&
    widthsPThroughE.every(w=>Number.isSafeInteger(w)&&cut<w)&&
    widthsPThroughE.slice(0,3).every(w=>cut+1<w);
}
// Both columns require SAME actual rows/maps and shared next states.
// Only the first D coefficient is required to lie in {0,11}.
