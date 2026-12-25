function fullColumns(prefix,W){if(prefix.length>W)return null;const q=Array(W).fill(null);for(let i=0;i<prefix.length;i++){const j=W-1-i,v=prefix[i];if(q[i]!==null&&q[i]!==v)return null;if(q[j]!==null&&q[j]!==v)return null;q[i]=v;q[j]=v;}if(q.some(v=>v===null))return null;if(W%2===1&&q[Math.floor(W/2)]%2!==0)return null;return q;}
function colValue(q){let v=0n,p=1n;for(const a of q){v+=BigInt(a)*p;p*=10n;}return v;}
function reverseNat(n){let q=n,r=0n;while(q){r=10n*r+q%10n;q/=10n;}return r;}
function numericColumns(n){const digits=n.toString().split("").reverse().map(Number),L=digits.length;return {width:L,columns:digits.map((x,i)=>x+digits[L-1-i])};}
function checkForward(firstSuccessor,history){let v=firstSuccessor;const rows=[];for(let i=1;i<history.length;i++){const row=numericColumns(v),actual=row.columns.slice(0,6),ok=JSON.stringify(actual)===JSON.stringify(history[i]);rows.push({index:i,value:v.toString(),width:row.width,prefix:actual,expected:history[i],pass:ok});if(!ok)return{pass:false,first_mismatch:i,rows};v+=reverseNat(v);}return{pass:true,rows};}

function analyzeFiniteForward(histories,supports,minWidth=9,maxWidth=16){
const byid=new Map(histories.map(x=>[x.id,x])),out=[];
for(const support of supports){const hist=byid.get(support.id),widths=[];for(let W=minWidth;W<=maxWidth;W++){let shapeCount=0,mod11Count=0,mod3Count=0;const checked=[];for(const code of support.starts){const prefix=[...hist.words[0],Math.floor(code/19),code%19],q=fullColumns(prefix,W);if(!q)continue;shapeCount++;const V=colValue(q),r11=Number(V%11n),r3=Number(V%3n);if(r11!==0)continue;mod11Count++;if(r3===0)continue;mod3Count++;checked.push({initial_code:code,columns:q,successor:V.toString(),mod11:r11,mod3:r3,forward:checkForward(V,hist.words)});}widths.push({width:W,shape_count:shapeCount,mod11_count:mod11Count,mod3_count:mod3Count,full_history_survivors:checked.filter(x=>x.forward.pass),checked});}out.push({id:hist.id,lane:hist.lane,history:hist.words,initial_codes:support.starts,widths});}return out;
}
export { fullColumns, colValue, reverseNat, numericColumns, checkForward, analyzeFiniteForward };
