function extractP53Cut59(rows) {
  const vals = s => [...s].map(c => c.codePointAt(0) - 48);
  const decode = (h,n) => ({overflow:h,low:Math.floor(n/20),high:Math.floor(n/10)%2,delay:h===0?-1:n%10,started:true});
  const cut = 59;
  const prefixes = rows.slice(0,13).map(r => vals(r.raw).slice(0,cut));
  const edges = rows.slice(0,12).map((r,j) => {
    const originalPorts = vals(r.ports).map(n => decode(r.g,n));
    const start = {overflow:r.g,low:0,high:r.g,delay:r.g===0?-1:1,started:false};
    const states = [start].concat(originalPorts.slice(1,cut+1));
    return {phase:j,overflow:r.g,input:prefixes[j],output:prefixes[j+1],states,port:states[cut],
      raw_input_at_cut:vals(r.raw)[cut],raw_output_at_cut:vals(rows[j+1].raw)[cut],
      original_encoded_ports:r.ports.slice(0,cut+1)};
  });
  return {period:12,length:cut,prefixes,edges};
}
