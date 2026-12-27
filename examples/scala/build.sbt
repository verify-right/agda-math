val zioVersion = "2.1.28"

lazy val root = project
  .in(file("."))
  .settings(
    name         := "agda-math-examples",
    scalaVersion := "3.10.1",
    libraryDependencies ++= Seq(
      "dev.zio" %% "zio-test"     % zioVersion % Test,
      "dev.zio" %% "zio-test-sbt" % zioVersion % Test
    ),
    testFrameworks := Seq(new TestFramework("zio.test.sbt.ZTestFramework"))
  )
