return function(){
const div=x=>Math.floor(x/10),rem=x=>x%10,rows=[];
function lows(q){let c=[0];for(let x of q)c.push(div(x+c[c.length-1]));return c;}
function far(q,k,b){let f=[];f[k]=b;for(let i=k-1;i>=0;i--)f[i]=div(q[i]+f[i+1]);return f;}
function emit(q,f,g,k){let c=lows(q),a=[];for(let i=0;i<=k;i++)a.push(rem(q[i]+c[i])+(g?(i?rem(q[i-1]+f[i]):1):rem(q[i]+f[i+1])));return a;}
for(let mask=0;mask<256;mask++){let b=Array.from({length:8},(_,i)=>mask>>i&1);
let x=[4,9,15,5,11,9,14,8],fx=far(x,8,b[0]),w=emit(x,fx,0,7);
let fw=far(w,8,b[1]),v=emit(w,fw,1,7),fv=far(v,8,b[2]),u=emit(v,fv,1,7);
let fu=far(u,8,b[3]),a=emit(u,fu,0,7),fa=far(a,8,b[4]),r2=emit(a,fa,0,5);
let f2=far(r2,6,b[5]),r1=emit(r2,f2,0,5),f1=far(r1,6,b[6]),d=emit(r1,f1,0,5),fd=far(d,6,b[7]);
rows.push({mask,boundary:b,x,w,v,u,r3:a,r2,r1,d,far:{x:fx,w:fw,v:fv,u:fu,r3:fa,r2:f2,r1:f1,d:fd},selected:(4<=d[4]&&d[4]<=9)||(13<=d[4]&&d[4]<=18),neutral:d[4]!==9||fd[5]===0});}
let checks=[];const test=(name,f)=>checks.push({name,pass:rows.every(f)});
test("all seven modes",r=>[r.far.x[0],r.far.w[0],r.far.v[0],r.far.u[0],r.far.r3[0],r.far.r2[0],r.far.r1[0]].join()==="0,1,1,0,0,0,0");
test("W sixth/eighth",r=>r.w[5]===0&&r.w[6]===9&&[17,18].includes(r.w[7]));
test("V sixth/eighth",r=>r.v[5]===3&&r.v[6]===10&&[7,8].includes(r.v[7]));
test("U sixth/eighth",r=>r.u[5]===9&&r.u[6]===4&&[8,9].includes(r.u[7]));
test("r3 forced",r=>r.r3[4]===0&&r.r3[5]===9&&r.far.r3[6]===1);
test("r3 neutral branch",r=>r.r3[6]!==9||r.r3[7]>=16);
test("r2 forced",r=>r.r2[4]===2&&r.r2[5]===9);
test("r1 both branches",r=>r.r1[4]===4+r.boundary[5]&&r.r1[5]===(r.boundary[5]===0?18:9));
test("D domain branches",r=>r.boundary[5]===0?r.d[4]===9:[10,11].includes(r.d[4]));
test("selected forces branch0",r=>!r.selected||r.boundary[5]===0);
test("selected final port",r=>!r.selected||(r.d[4]===9&&[16,17].includes(r.d[5])&&r.far.d[5]===1));
test("no complete local model",r=>!(r.selected&&r.neutral));
return{schema:"p196.future9148.new-local-equation-check.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,rows,selected_count:rows.filter(r=>r.selected).length,complete_models:rows.filter(r=>r.selected&&r.neutral).length,scope:"256 new boundary-bit profiles, no old layer replay, no actual orbit occurrence or width lift asserted; Lean unexecuted"};
};
