(function() {
const results=[];const check=(label,actual,expected)=>{const pass=JSON.stringify(actual)===JSON.stringify(expected);results.push({label,pass,actual,expected});if(!pass)throw Error(label);};
const rows=[
[3,3,1,0,2,5,14,14,5,2,0,1,3,3],
[6,6,2,0,4,11,9,9,11,4,0,2,6,6],
[12,12,4,0,9,3,0,0,3,9,0,4,12,12],
[3,6,7,4,9,12,3,0,3,12,9,4,7,6,3],
[6,12,14,9,9,4,7,0,7,4,9,9,14,12,6],
[13,5,9,9,9,9,14,0,14,9,9,9,9,5,13]];
function carry(a){let c=[0];for(const x of a)c.push(Math.floor((x+c[c.length-1])/10));return c;}
function output(a){const c=carry(a),b=a.map((x,i)=>(x+c[i])%10);if(c[a.length])b.push(c[a.length]);return b;}
function next(a){const d=output(a);return d.map((x,i)=>x+d[d.length-1-i]);}
function value(a){return a.reduce((v,x,i)=>v+BigInt(x)*10n**BigInt(i),0n);}
function reverse(n){return BigInt(n.toString().split("").reverse().join(""));}
const expected=["22101377210011","33102654520133","66205200140266","132409300390532","367502304294763","734994707500526","1360000414999963"];
const values=rows.map(value);
check("six row values",values.map(String),expected.slice(1));
check("six complete growth bits",rows.map(a=>carry(a).at(-1)),[0,0,1,0,0,1]);
check("all rows coefficient/symmetry/middle admissibility",rows.every(a=>a[0]>0&&a.every((x,i)=>x<=18&&x===a[a.length-1-i]&&(i!==a.length-1-i||x%2===0))),true);
for(let i=0;i<5;i++)check("complete physical join "+i,next(rows[i]),rows[i+1]);
check("all emitted digit values",rows.map(a=>String(value(output(a)))),expected.slice(1));
for(let i=0;i<6;i++){let n=BigInt(expected[i]);check("numeric reverse-add "+i,String(n+reverse(n)),expected[i+1]);}
check("all seven nonpalindromes",expected.every(s=>s!==s.split("").reverse().join("")),true);
check("all seven divisible by11",expected.map(s=>Number(BigInt(s)%11n)),[0,0,0,0,0,0,0]);
check("all seven mod3",expected.map(s=>Number(BigInt(s)%3n)),[1,2,1,2,1,2,1]);
const local=[];
for(const p of [[6,6,2,0],[6,6,6,10],[6,6,6,9],[6,6,6,14]]){
const nc=[],gc=[];
function ng(prefix,lows,highs,k){if(k===4){nc.push({prefix,lows,highs});return;}for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){let l=lows.at(-1),h=highs.at(-1),u=Math.floor((x+l)/10);if(h!==Math.floor((x+z)/10))continue;if((x+l)%10+(x+z)%10!==p[k])continue;ng([...prefix,x],[...lows,u],[...highs,z],k+1);}}
function grow(prefix,lows,highs,k){if(k===4){gc.push({prefix,lows,highs});return;}for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){let l=lows.at(-1),h=highs.at(-1),u=Math.floor((x+l)/10);if(h!==Math.floor((x+z)/10))continue;if((x+l)%10+(prefix[k-1]+h)%10!==p[k])continue;grow([...prefix,x],[...lows,u],[...highs,z],k+1);}}
ng([3],[0,0],[0,0],1);
for(let h1=0;h1<=1;h1++)grow([15],[0,1],[1,h1],1);
local.push({target:p,ng:nc,g:gc});
}
check("NG case counts",local.map(c=>c.ng.length),[1,1,1,1]);
check("G case counts",local.map(c=>c.g.length),[0,12,12,12]);
check("NG source prefixes",local.map(c=>c.ng[0].prefix),[[3,3,1,0],[3,3,3,5],[3,3,3,4],[3,3,3,7]]);
check("G retained equations",local.every(c=>c.g.every(s=>s.prefix[3]+6===c.target[3]+9*s.highs[3]&&s.lows[4]===s.highs[3])),true);
return {status:"PASS",kind:"independent finite arithmetic only; no Lean acceptance or global orbit claim",counts:{pass:results.length,fail:0},checks:results,complete_local_cases:local,rows};})()
