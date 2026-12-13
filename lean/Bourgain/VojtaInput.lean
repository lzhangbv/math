import OAI.NumberTheory.Vojta.Main
import OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound

/-! The number-field log-Jacobian estimate used in OAI's proof of the
truncated height inequality. This is the arithmetic input in our chart
calculation. Compare Vojta/Geometry/RationalReduction.lean. -/
open OAI.NumberTheory.Vojta.Geometry

namespace Bourgain.Adelic

theorem verifiedJacobian : ArithmeticJacobian.BoundedDegreeJacobianBound :=
  ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry
    (arithLimitTheorem (Boundary.rational Jacobian.integerJacobianBound))
    (tensorBound InvariantTheory.tensorPrinciple dlogIsometry)

end Bourgain.Adelic
