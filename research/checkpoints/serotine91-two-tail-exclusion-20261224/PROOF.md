# Coefficient-two tail exclusion

The public theorem keeps an admissible row q, its one growing successor S, two nongrowing successors Z and W, an interior index i, and the actual low/reflected carries. It proves False from q(i−1)=2 and W(i)≤9 with the retained next-column cuts. It has no free carry parameter.

The growth equation, q-low(i)=0 and q-back(i−1)=0 give S(i)=q(i)%10+2+q-back(i), hence S(i)≥2. The actual zero reflected S cut gives S(i)≤9. The actual zero reflected Z cut gives Z(i)≤9, so Z-low(i+1)=0. Since Z-low(i)=0, W(i)=2*Z(i)+Z-back(i+1); W-small implies Z(i)≤4.

There are two explicit S cases. If S(i)≤8, S-low(i+1)=0 and Z(i)=2*S(i)+1+S-back(i+1)≥5. If S(i)=9, the zero reflected S cut forces S-back(i+1)=0, S-low(i+1)=1, and Z(i)=9. Both contradict Z(i)≤4. The wrap case is preserved explicitly in the source.

For the modified-U5 application, the existing selected-exit condition is i₀+1<A/2, and the following row index is j=i₀+2. The core is used at m=j+1=i₀+3. Existing E=A+1 and L=E+1 imply m<A<L; no new actual-orbit room premise is needed. The complete parent, the Q_j=9 return, and all unrelated odd-U4 terminal alternatives remain outside this small core and are preserved by a subsequent consumer.

