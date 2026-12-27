# Middle-prefix closure to the maximal retained fifth coefficient

Status: preliminary analytic proof with uncompiled Lean source.

The generic theorem has18 explicit arguments. All three rows use the SAME width W, two exact nongrowing transitions H→G→F, 和 the actual growing transition from F. H4=6,H5=18,G4=14,F3=5,F4=9 are supplied coefficients, not independently chosen carry values.

Admissibility bounds every carry by1. Hence low carries are cH5=0,cG5=1,cF4=0. The exact nongrowth emission formula gives G5=8+(18+bH6) mod10, hence G5∈{16,17}. The SAME next edge gives F5=(G5+1) mod10+(G5+bG6) mod10, hence13≤F5≤16.

The actual reflected carry recurrence gives bF5=floor((F5+bF6)/10)=1, followed by bF4=floor((9+bF5)/10)=1. The delayed reflected output at F3 is therefore6. The growing emission at index4 is9+6=15.

For the retained actual middle prefix, the prior backward19 source gives H5=18. The existing forward8 companion then forces G4=14. The accepted retained table gives F4=9, 和 its unchanged A-prefix relation is A4=r+7. Applying this new generic source to the SAME rows forcesr=8. The complete actual consumer still needs formalization.

No finite center/width, selected index, actual196 occurrence, or local carry realization is asserted by the generic theorem. The64-row numerical checker confirms only the local arithmetic used by this analytic proof; it is not a Lean proof premise.
