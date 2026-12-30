return function(treeFiles) {
const fullGuard = (function(){return function(seed,expected){
function row(v){const s=v.toString(),d=[...s].reverse().map(Number),L=d.length,q=d.map((x,i)=>x+d[L-1-i]),c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return {value:s,digits_lsf:d,width:L,columns:q,carries:c,palindrome:s===[...s].reverse().join("")};}
const next=n=>n+BigInt([...n.toString()].reverse().join(""));
const rows=[row(BigInt(seed))];for(let i=0;i<3;i++)rows.push(row(next(BigInt(rows.at(-1).value))));
const A=rows[0],R=rows[1],S=rows[2],L=A.width;
const mix=(x,y,a,b)=>(y+Math.floor((x+a)/10))%10+(x+Math.floor((y+b)/10))%10;
const lowGuard=(a,l,h)=>(a===9&&l+h>=1)||(a!==9&&2*(a%10)+l+h<=9);
const coefficients=Array.from({length:L+1},(_,i)=>i===0||i===L?A.columns[0]%10+1:mix(A.columns[i-1],A.columns[i],A.carries[i-1],A.carries[L-1-i]));
const guards=coefficients.map((a,i)=>({i,a,left:R.carries[i],right:R.carries[L-i],holds:lowGuard(a,R.carries[i],R.carries[L-i])}));
const checks={source_head13:A.columns[0]===13,clock100:A.carries[L]===1&&R.carries[L+1]===0&&S.carries[L+1]===0,widths:A.width+1===R.width&&R.width===S.width&&S.width===rows[3].width,source_coefficients_are_actual_first_successor:coefficients.every((a,i)=>a===R.columns[i]),full_SourceGuard:guards.every(x=>x.holds),first_relative_palindrome3:rows.slice(0,3).every(x=>!x.palindrome)&&rows[3].palindrome,final_pre_palindrome_all_low:S.columns.every(x=>x<=9),expected_states:!expected||expected.every((v,i)=>rows[i].value===v)};
return {schema:"fixed-head13-full-guard-test-v1",classification:"COMPUTATIONAL_FIXED_WORD_ONLY_NO_ACTUAL196_ATTACHMENT",seed,rows,sourceCoefficients:coefficients,guards,checks,relative_start_only:true,sourceGuard_definition:"e5d5d29cb75f6f56f11b506034a4caf278272d4b",arbitrary_seed_survey:false};
};})();
const lookup = (function(){return function(treeFiles,words){
const defs=new Map(),cache=new Map();
for(const f of treeFiles){const re=/def\s+(\w+)\s*:\s*CodeTree\s*:=\s*([^\n]+)/g;let m;while((m=re.exec(f.body)))defs.set(m[1],m[2]);}
function tree(name){if(cache.has(name))return cache.get(name);const s=defs.get(name);if(!s)throw Error("Missing tree "+name);const ts=s.match(/\(|\)|\.node|\.empty|leaf\d{4}|\d+/g)||[];let i=0;function term(){const t=ts[i++];if(t==="("){const n=term();if(ts[i++]!==")")throw Error("close");return n;}if(t===".empty")return null;if(t===".node"){const k=Number(ts[i++]),r=Number(ts[i++]);return {k,r,l:term(),h:term()};}if(/^leaf\d{4}$/.test(t||""))return tree(t);throw Error("token "+t);}const v=term();if(i!==ts.length)throw Error("trailing");cache.set(name,v);return v;}
const root=tree("fset");
function member(w){const key=w.reduce((a,x)=>19*a+x,1),path=[];let t=root;while(t){path.push(t.k);if(key===t.k)return {word:w,code:key,rank:t.r,path};t=key<t.k?t.l:t.h;}return {word:w,code:key,rank:null,path};}

return words.map(member);
};})();
function row(n) {
  const s=n.toString(),digits=[...s].reverse().map(Number),L=digits.length;
  const q=digits.map((x,i)=>x+digits[L-1-i]),carry=[0];
  for(const x of q)carry.push(Math.floor((x+carry[carry.length-1])/10));
  return {value:s,width:L,digits_lsf:digits,columns:q,carries:carry,
    palindrome:s===[...s].reverse().join(""),mod3:Number(n%3n),
    mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)};
}
const reverse=n=>BigInt([...n.toString()].reverse().join(""));
function chain(digits) {
  const h=BigInt([...digits].reverse().join("")),p=h+reverse(h),g=p+reverse(p);
  const H=row(h),P=row(p),G=row(g),guard=fullGuard(g.toString(),null);
  return {h:H,p:P,g:G,guard,
    checks:{two_steps_exact:(h+reverse(h)===p)&&(p+reverse(p)===g),
      h_growth:H.carries[H.width]===1,p_nongrowth:P.carries[P.width]===0,
      oldest_head15:H.columns[0]===15,p_head6:P.columns[0]===6,
      p_reflected_inlet1:P.carries[P.width-1]===1,p_outer51:P.digits_lsf[0]===5&&P.digits_lsf[P.width-1]===1,
      first_relative_palindrome5:!H.palindrome&&!P.palindrome&&guard.checks.first_relative_palindrome3,
      full_guard:guard.checks.full_SourceGuard,clock100:guard.checks.clock100}};
}
const small=chain([6,3,3,9]);
const d=Array(48).fill(3);
for(const [i,v] of [[0,6],[47,9],[2,2],[44,4],[4,2],[6,5],[41,1]])d[i]=v;
const large=chain(d);
const forward_lookup=lookup(treeFiles,[large.h,large.p,large.g].map(x=>x.columns.slice(0,3)));
const scalar_phase=[large.h,large.p,...large.guard.rows].map((x,i)=>{
  const hypothetical_clock=113+i;
  const mod9=Number(7n*2n**BigInt(hypothetical_clock)%9n);
  let mod99=null;
  for(let j=0;j<9;j++)if((11*j)%9===mod9)mod99=11*j;
  const observed=Number(BigInt(x.value)%99n);
  return {hypothetical_clock,mod9,mod11:0,mod99,fixed_mod99:observed,matches:mod99===observed};
});
const allowed=(x,y)=>{
  const w=z=>z%10+Math.floor(z/10),np=z=>z<=5||(9<=z&&z<=14)||z===18;
  const low=z=>z<=4||(9<=z&&z<=14);
  return (x===9&&np(y))||(y===9&&np(x))||(x!==9&&y!==9&&low(w(x)+w(y)));
};
return {schema:"bounded-two-fixed-certificate-and-three-prefix-check-v1",
  search:false,classification:"COMPUTATIONAL_EVIDENCE_ONLY_NO_ACTUAL196_ATTACHMENT",
  selection:{small:"The previously displayed9336 growth-arm witness.",
    large:"Exactly one predetermined48-digit digit list; no alternate fixture was tried."},
  small,large,forward_lookup,scalar_phase,
  head12_boundary:{predecessor:[6,8,7,15],nongrowing:true,low_carry:[0,0,0,0,1],
    beta1:0,beta2:0,beta3:1,beta4:[0,1],successor:[12,16,15,[10,11]],
    allowed_15_10:allowed(15,10),allowed_15_11:allowed(15,11)},
  qualification:"The large oldest prefix fails the accepted FwdW3 necessary condition. Scalar phase compatibility and relative first-hit do not supply actual history. All four actual head cases remain open."};
};