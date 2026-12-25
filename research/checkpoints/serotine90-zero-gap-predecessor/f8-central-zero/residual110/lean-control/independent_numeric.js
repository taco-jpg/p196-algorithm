function verifyFiniteControl() {
  const seed = 23411255596686692036571407463029557559444211331n;
  const expectedWidths = [47,47,47,48,48,49,50,50,50,50];
  const expectedClocks = [0,0,1,0,1,1,0,0,0];
  const reverse = n => BigInt(n.toString().split("").reverse().join(""));
  const digits = n => Array.from(n.toString(), Number).reverse();
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const records = [];
  let n = seed;
  for (let time=0; time<10; time++) {
    const ds=digits(n), width=ds.length;
    const columns=ds.map((d,i)=>d+ds[width-1-i]);
    const carries=[0], outputDigits=[];
    for(let i=0;i<width;i++){
      const total=columns[i]+carries[i];
      outputDigits.push(total%10); carries.push(Math.floor(total/10));
    }
    const clock=carries[width], successorDigits=outputDigits.slice();
    if(clock)successorDigits.push(clock);
    const successorColumns=successorDigits.map((d,i)=>d+successorDigits[successorDigits.length-1-i]);
    const weightedColumns=columns.reduce((sum,x,i)=>sum+BigInt(x)*10n**BigInt(i),0n);
    const next=n+reverse(n);
    const record={
      time,number:n.toString(),width,lsf_digits:ds,columns,carries,clock,
      successor_digits:successorDigits,successor_columns:successorColumns,
      numerical_reverse:reverse(n).toString(),
      weighted_column_value:weightedColumns.toString(),
      canonical_leading_nonzero:ds[width-1]>0,
      all_digits_below10:ds.every(x=>x>=0&&x<10),
      columns_admissible:columns[0]>0&&columns.every(x=>x>=0&&x<=18)&&columns.every((x,i)=>x===columns[width-1-i])&&(width%2===0||columns[(width-1)/2]%2===0),
      reverse_add_exact:weightedColumns===next,
      carry_render_exact:same(successorDigits,digits(next)),
      modulo:{mod3:Number(n%3n),mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)},
      palindrome:n===reverse(n)
    };
    records.push(record);
    if(time<9)n=next;
  }
  const edges=[];
  for(let i=0;i<9;i++){
    const from=records[i],to=records[i+1];
    edges.push({
      from:i,to:i+1,clock:from.clock,
      numeric_step:BigInt(from.number)+BigInt(from.numerical_reverse)===BigInt(to.number),
      exact_next_width:from.width+from.clock===to.width,
      full_canonical_digit_join:same(from.successor_digits,to.lsf_digits),
      full_pair_column_join:same(from.successor_columns,to.columns),
      joined_columns:to.width
    });
  }
  const p=records[3],T=records[4],e=records[6],h=records[7],k=records[8],m=records[9],j=17,v=24;
  const checks={
    ten_canonical_numbers:records.length===10&&records.every(r=>r.canonical_leading_nonzero&&r.all_digits_below10&&r.columns_admissible),
    exact_widths:same(records.map(r=>r.width),expectedWidths),
    exact_nine_clocks:same(records.slice(0,9).map(r=>r.clock),expectedClocks),
    nine_numeric_steps:edges.every(r=>r.numeric_step),
    nine_width_joins:edges.every(r=>r.exact_next_width),
    nine_full_digit_joins:edges.every(r=>r.full_canonical_digit_join),
    nine_full_pair_joins:edges.every(r=>r.full_pair_column_join),
    ten_divisible_by11:records.every(r=>r.modulo.mod11===0),
    ten_nondivisible_by3:records.every(r=>r.modulo.mod3!==0),
    p_head_4_9_15_9:same(p.columns.slice(0,4),[4,9,15,9]),
    T_width_2v:T.width===2*v,
    minimum_gap7:v===j+7,
    T_head_9_9_10:same(T.columns.slice(0,3),[9,9,10]),
    T_full_nine_collar:T.columns.slice(3,j).every(x=>x===9),
    T_tail_4_17_16_5_9_13_2:same(T.columns.slice(j,j+7),[4,17,16,5,9,13,2]),
    e18_is8:e.columns[18]===8,
    e19_through23_are9:e.columns.slice(19,24).every(x=>x===9),
    e24_is10:e.columns[24]===10,
    h24_is1:h.columns[24]===1,
    k24_is3:k.columns[24]===3,
    m24_is7:m.columns[24]===7,
    all_m_columns_at_most9:m.columns.every(x=>x<=9),
    all_carry_renderings:records.every(r=>r.reverse_add_exact&&r.carry_render_exact)
  };
  return {
    schema:"p196-independent-fixed47-central-zero110-control-v1",
    seed:seed.toString(),
    status:Object.values(checks).every(Boolean)?"DIRECT_FIXED_ARITHMETIC_PASS":"FAILED",
    records,edges,checks,
    requested_fact_locations:{p:3,T:4,intermediate_growth_row:5,e:6,h:7,k:8,m:9,j,v},
    extra_recorded_data:{
      first_four_column_heads:records.slice(0,4).map(r=>r.columns.slice(0,5)),
      final_m_max:Math.max(...m.columns),
      h_carry26:h.carries[26],
      checked_pair_join_columns:edges.reduce((sum,x)=>sum+x.joined_columns,0)
    },
    scope:"Nine steps from the supplied finite seed only. No actual196 membership, predecessor before the seed, or global P196 conclusion.",
    lean_status:"Independent arithmetic only; no Lean compilation or acceptance is inferred. A parent Lean source pin has not yet been supplied.",
    target_census:0
  };
}

const result = verifyFiniteControl();
if (result.status !== "DIRECT_FIXED_ARITHMETIC_PASS") throw new Error("Fixed control check failed");
console.log(JSON.stringify(result, null, 2));
