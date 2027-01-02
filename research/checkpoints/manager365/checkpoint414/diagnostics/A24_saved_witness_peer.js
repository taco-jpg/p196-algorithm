function checkSavedWitness(input) {
  const failures=[], checks=[];
  const check=(label,value)=>{checks.push({label,passed:!!value});if(!value)failures.push(label);};
  const decode=a=>[
    {overflow:0,low:a[0],high:a[1],delay:-1,started:true},
    {overflow:1,low:a[2],high:a[3],delay:a[4],started:true},
    {overflow:0,low:a[5],high:a[6],delay:-1,started:true},
    {overflow:1,low:a[7],high:a[8],delay:a[9],started:true},
    {overflow:0,low:a[10],high:a[11],delay:-1,started:true}];
  const ports=(s,o,l,h)=>s.overflow===o&&s.low===l&&s.high===h;
  const balance=(s,n)=>s.overflow===1&&s.low<=1&&s.high<=1&&Math.max(0,s.delay)+s.low===n+s.high;
  const terminal=(s,c)=>((s.started||((c??0)>0))&&(c===null?s.low===s.high:(c<=18&&c%2===0&&Math.floor((c+s.low)/10)===s.high)));
  const emit=(s,q,b)=>s.overflow===0?(q+s.low)%10+(q+b)%10:(q+s.low)%10+Math.max(0,s.delay);
  const step=(s,q,z)=>q>=0&&q<=18&&(s.started||q>0)&&z.high>=0&&z.high<=1&&Math.floor((q+z.high)/10)===s.high&&z.overflow===s.overflow&&z.low===Math.floor((q+s.low)/10)&&z.delay===(s.overflow===0?-1:(q+z.high)%10)&&z.started===true;
  const nodes=input.witness.nodes.map(x=>decode(x.coordinates));
  check("path_nodes_edges",nodes.length===input.witness.edges.length+1);
  check("natural_edge_labels",input.witness.edges.every(e=>e.labels.length===6&&e.labels.every(q=>Number.isInteger(q)&&q>=0)));
  for(let j=0;j<nodes.length;j++)for(let r=0;r<5;r++){const s=nodes[j][r];check("bounds_"+j+"_"+r,s.low>=0&&s.low<=1&&s.high>=0&&s.high<=1&&Number.isInteger(s.low)&&Number.isInteger(s.high)&&s.started&&(s.overflow===0?s.delay===-1:s.delay>=0&&s.delay<=9&&Number.isInteger(s.delay)));}
  const first=nodes[0],high=ports(first[2],0,1,1)&&ports(first[3],1,1,1)&&Math.max(0,first[3].delay)===0&&ports(first[4],0,0,0);
  const six=ports(first[2],0,0,1)&&first[3].overflow===1&&first[3].low===1&&first[3].high<=1&&Math.max(0,first[3].delay)===4+first[3].high&&ports(first[4],0,1,0);
  check("original_H7_start",(high||six)&&balance(first[1],7));
  check("reported_start_mode",input.witness.start_mode==="SixLow/H7"?six:high);
  for(let j=0;j<input.witness.edges.length;j++){const e=input.witness.edges[j],s=nodes[j],z=nodes[j+1],v=e.labels;check("edge_ids_"+j,e.from===input.witness.nodes[j].code&&e.to===input.witness.nodes[j+1].code&&e.q===v[0]);for(let r=0;r<5;r++){check("Transition_"+j+"_"+r,step(s[r],v[r],z[r]));check("emit_"+j+"_"+r,emit(s[r],v[r],z[r].high)===v[r+1]);}check("binary_D_"+j,v[5]===0||v[5]===11);}
  const s=nodes[nodes.length-2],z=nodes[nodes.length-1],bit=input.witness.center_bit,last=input.witness.edges.at(-1);
  check("center_bit",bit===0||bit===1);
  check("p_center_ports",s[0].low===1&&s[0].high===bit);
  check("p_center_terminal",terminal(s[0],8+10*bit));
  check("h_center_terminal",terminal(s[1],18));
  check("h_center_balances",balance(s[1],5)&&balance(z[1],9));
  check("h_center_ports",ports(z[1],1,1,s[1].low));
  check("h_center_delay",Math.max(0,z[1].delay)===8+s[1].low);
  check("center_labels",last.labels[0]===8+10*bit&&last.labels[1]===18&&last.labels[2]===14&&last.labels[3]===9);
  check("g_terminal",terminal(z[2],null));
  check("f_terminal",terminal(z[3],null));
  check("e_terminal",terminal(z[4],0));
  check("e_center_emission",emit(z[4],0,z[4].low)===0);
  return {schema:"A24_SAVED_WITNESS_PEER_V1",status:failures.length?"FAILED":"SAVED_ABSTRACT_WITNESS_CHECKED",checks,failed:failures.length,failures,scope:"Only the saved13-edge necessary-projection witness; no graph search, physical realization, original196 orbit, first-hit or Lean verification."};
}
