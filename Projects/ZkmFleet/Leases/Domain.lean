/-! Symbols used in the batch job projection. -/
namespace Fleet.Leases

inductive Selector where
  | worker | job | lease

inductive Relay where
  | dropClient | wait | retry

/-- Eligible means that the transport and lease checks allow admission to
continue. It does not imply successful launch. -/
inductive Replay where
  | acknowledge | refuse | eligible

end Fleet.Leases
