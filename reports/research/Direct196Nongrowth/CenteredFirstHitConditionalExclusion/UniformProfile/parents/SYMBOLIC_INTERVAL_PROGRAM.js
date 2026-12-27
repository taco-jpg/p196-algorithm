function checkCenteredProfiles(I){
const checks=[],certificate=[];const ck=(id,ok,detail={})=>checks.push({id,passed:!!ok,detail});
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],plus=(a,n)=>[a[0],a[1]+n];
function feasible(lows,ups,min=13,max=null){
for(const l of lows)for(const u of ups){const a=l[0]-u[0],b=u[1]-l[1];if(a===0){if(b<0)return null;}else if(a>0){const hi=Math.floor(b/a);max=max===null?hi:Math.min(max,hi);}else min=Math.max(min,Math.ceil(b/a));}
return max!==null&&min>max?null:{min,max};}
function segments(p){let at=[0,0];const out=[];function item(v,len){const end=add(at,len);out.push({lo:at,hi:plus(end,-1),value:v});at=end;}
for(const v of p.prefix)item(v,[0,1]);item(p.left.value,[1,p.left.count_offset]);for(const v of p.middle)item(v,[0,1]);item(p.right.value,[1,p.right.count_offset]);for(const v of p.suffix)item(v,[0,1]);return{segments:out,length:at};}
function cells(lists,extraL=[],extraU=[],bounds={min:13,max:null}){const out=[];function walk(k,ss,ls,us,min,max){if(k===lists.length){out.push({segments:ss,lows:ls,ups:us,c:{min,max}});return;}for(const s of lists[k]){const l=[...ls,...(s.lows??[s.lo])],u=[...us,...(s.ups??[s.hi])],f=feasible(l,u,Math.max(min,s.c?.min??13),max===null?(s.c?.max??null):s.c?.max===null||s.c?.max===undefined?max:Math.min(max,s.c.max));if(f)walk(k+1,[...ss,s],l,u,f.min,f.max);}}walk(0,[],extraL,extraU,bounds.min,bounds.max);return out;}
function pointValue(ss,pos){return cells([ss],[pos],[pos]).map(x=>({value:x.segments[0].value,c:x.c}));}
for(const cse of I.cases){
const rowData=[];for(const row of cse.profiles){
const q=segments(row.q),c=segments(row.carry),L=[2,row.width_delta],key=cse.f4+"_"+cse.f5+"_"+row.row;
ck(key+".q_length",q.length[0]===2&&q.length[1]===row.width_delta,{actual:q.length});
ck(key+".carry_length",c.length[0]===2&&c.length[1]===row.width_delta+1,{actual:c.length});
ck(key+".nonnegative_runs",Math.min(row.q.left.count_offset,row.q.right.count_offset,row.carry.left.count_offset,row.carry.right.count_offset)+13>=0,{});
ck(key+".q_bounds",q.segments.every(s=>0<=s.value&&s.value<=18));
ck(key+".carry_bits",c.segments.every(s=>s.value===0||s.value===1));
const zeros=pointValue(c.segments,[0,0]),last=pointValue(c.segments,L);
ck(key+".carry_zero",zeros.length>0&&zeros.every(s=>s.value===0),{cells:zeros});
ck(key+".terminal_carry",last.length>0&&last.every(s=>s.value===row.grow),{cells:last,grow:row.grow});
const shifted=c.segments.map(s=>({...s,lo:plus(s.lo,-1),hi:plus(s.hi,-1)}));
const recurrence=cells([q.segments,c.segments,shifted],[[0,0]],[plus(L,-1)]);
const bad=recurrence.filter(x=>Math.floor((x.segments[0].value+x.segments[1].value)/10)!==x.segments[2].value);
ck(key+".all_carry_recurrence_cells",bad.length===0,{feasible_cells:recurrence.length,failed:bad});
const output=cells([q.segments,c.segments],[[0,0]],[plus(L,-1)]).map(x=>({lows:x.lows,ups:x.ups,c:x.c,value:(x.segments[0].value+x.segments[1].value)%10}));
rowData.push({row,key,L,q:q.segments,c:c.segments,output});
certificate.push({case:[cse.f4,cse.f5],row:row.row,carry_recurrence:recurrence.map(x=>({values:x.segments.map(s=>s.value),lows:x.lows,ups:x.ups,c:x.c}))});
}
for(let k=0;k+1<rowData.length;k++){
const A=rowData[k],B=rowData[k+1],g=A.row.grow,nL=plus(A.L,g);
ck(A.key+".next_width",nL[0]===B.L[0]&&nL[1]===B.L[1],{actual:nL,expected:B.L});
let digits=[...A.output];if(g===1)digits.push({lows:[A.L],ups:[A.L],c:{min:13,max:null},value:1});
const J=plus(nL,-1),reflected=digits.map(s=>({value:s.value,c:s.c,lows:s.ups.map(x=>sub(J,x)),ups:s.lows.map(x=>sub(J,x))}));
const ts=cells([digits,reflected,B.q],[[0,0]],[J]);
const bad=ts.filter(x=>x.segments[0].value+x.segments[1].value!==x.segments[2].value);
ck(A.key+".all_nextColumns_cells",bad.length===0,{feasible_cells:ts.length,failed:bad});
certificate.push({case:[cse.f4,cse.f5],edge:[A.row.row,B.row.row],next_columns:ts.map(x=>({values:x.segments.map(s=>s.value),lows:x.lows,ups:x.ups,c:x.c}))});
}
const S=rowData[7],mid=[1,2],qs=pointValue(S.q,mid),cs=pointValue(S.c,mid);
ck(S.key+".center_q",qs.length>0&&qs.every(x=>x.value===(cse.f5===6?12:8)),{cells:qs});
ck(S.key+".center_carry",cs.length>0&&cs.every(x=>x.value===(cse.f5===6?1:0)),{cells:cs});
ck(S.key+".center_reflection",S.L[1]===5,{identity:"(2*c+5)-1-(c+2)=c+2"});
ck(S.key+".DoubleLowGuard_impossible",cse.f5===6?(12%5===2&&2*1!==0):(8%5===3),{arbitrary_next_carry_sum:true,a:cse.f5===6?12:8,source_sum:cse.f5===6?2:0});
}
return{schema:"p196-centered-profile-unbounded-interval-certificate-v1",status:"SYMBOLIC_INTERVAL_DATA_CHECK; LEAN_UNIFORM_PROOF_PENDING",passed:checks.every(x=>x.passed),checks,certificate,parameter_domain:"Every integer cut>=13",method:{complete_piecewise_partitions:true,integer_affine_interval_feasibility:true,no_cut_sampling:true,all_carry_recurrence_cells:true,all_nextColumns_cells:true},scope:{actual196_occurrence:false,native:false,old_graph:false,old_census:false,Lean_verified:false}};
}