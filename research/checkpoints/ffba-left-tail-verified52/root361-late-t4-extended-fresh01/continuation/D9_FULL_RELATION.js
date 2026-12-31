// Exploratory D9 full-word carry product. No Lean acceptance or all-width theorem.

function nextTerm(mask,a){
 let out=0n;
 for(let s=0;s<40;s++)if(mask&(1n<<BigInt(s))){const c=Math.floor(s/20),r=Math.floor((s%20)/10),p=s%10,d=a-p;
 if(d<0||d>9)continue;
 for(const x of [d-c,d-c+10])if(x>=0&&x<=18)for(let rn=0;rn<=1;rn++)if(Math.floor((x+rn)/10)===r){
 const ns=Math.floor((x+c)/10)*20+rn*10+(x+rn)%10;out|=1n<<BigInt(ns);
 }}
 return out;
}
function termStart(b){let m=0n;for(let c=0;c<2;c++)for(let r=0;r<2;r++){const p=b+r-c;if(p>=0&&p<=9)m|=1n<<BigInt(c*20+r*10+p);}return m;}
function termAccept(mask){mask=nextTerm(nextTerm(mask,10),13);for(let c=0;c<2;c++){const p=8-c;if(mask&(1n<<BigInt(c*20+p)))return true;}return false;}
const initRows=[[0,0,0],[0,1,9],[1,1,0],[0,0,3],[1,0,0],[0,0,6],[0,1,0],[1,0,8],[1,1,0],[1,0,7],[1,1,0],[1,0,9]];
function emitAt(st,index,a,out){
 if(a<0||a>18)return;
 if(index===12){const z={rows:st.rows,sc:st.sc,vc:Math.floor((a+st.vc)/10),tm:st.tm};out.push(z);return;}
 const [c,r,p]=st.rows[index];
 for(let rn=0;rn<2;rn++){
  if(Math.floor((a+rn)/10)!==r)continue;
  const cf=Math.floor((a+c)/10),rd=(a+rn)%10;
  const value=(a+c)%10+(index%2===0?rd:p);
  if(value>18)continue;
  let sc=st.sc;if(index===1&&sc<2){if(value!==9)continue;sc++;}
  const rows=st.rows.slice();rows[index]=[cf,rn,index%2===0?0:rd];
  emitAt({rows,sc,vc:st.vc,tm:st.tm},index+1,value,out);
 }
}
function initialStates(){
 const stageE=[],out=[];
 emitAt({rows:initRows,sc:0,vc:0,tm:termStart(2)},9,5,stageE);
 for(const s of stageE)emitAt(s,1,10,out);
 return unique(out);
}
function key(st){return st.rows.flat().join(",")+";"+st.sc+";"+st.vc+";"+st.tm.toString();}
function unique(xs){const m=new Map();for(const x of xs)m.set(key(x),x);return [...m.values()];}
function step(st,a){const tm=nextTerm(st.tm,a);if(tm===0n)return [];const out=[];emitAt({...st,tm},0,a,out);return unique(out);}
function finish(st){
 if(st.sc!==2||!termAccept(st.tm))return false;
 const rs=st.rows;
 if(rs[0][1]!==1||rs[1][1]!==0||2+rs[1][0]+rs[1][2]!==4||
 rs[2][1]!==0||rs[3][1]!==0||8+rs[3][0]+rs[3][2]!==16||
 rs[4][1]!==1||rs[5][1]!==1)return false;
 const outs=[];emitAt(st,6,4+rs[5][0]+rs[5][2],outs);
 for(const z of outs){const r=z.rows;if(r[6][1]===1&&r[7][1]===0&&2+r[7][0]+r[7][2]===4&&
 r[8][1]===0&&r[8][0]===0&&r[9][1]===0&&8+r[9][0]+r[9][2]===16&&
 r[10][1]===1&&r[11][1]===1&&4+r[11][0]+r[11][2]===10&&z.vc===1)return true;}
 return false;
}
function accepts(T){let xs=initialStates();for(const a of T){let out=[];for(const x of xs)out.push(...step(x,a));xs=unique(out);}return {count:xs.length,accepted:xs.some(finish)};}

console.log(accepts([4,2,1,1,5]));
